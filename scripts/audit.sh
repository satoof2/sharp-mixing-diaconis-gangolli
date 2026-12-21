#!/bin/sh
# DG 統合検査。ソース・.lake/build・.lake/packages には書き込まない。
# 前提: リポジトリルートで `lake exe cache get` と `lake build` を実行済みであること
# （依存パッケージのビルド済み .olean を .lake/packages から読む）。
#
# 使い方（どこからでも可）:
#   sh scripts/audit.sh
# 環境変数:
#   LEAN_BIN        Lean 4.19.0 の lean（既定 ~/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean）
#   DG_JOBS         同時に走らせる lean プロセス数（既定 1、上限 4）。各 lean は -j 1。
#   DG_ROUNDS       入力変更時の再確認を含む最大周回数（既定 3）
#   DG_TIMEOUT      1 モジュールあたりの秒数上限（既定 3600）
#   DG_KEEP_BUILD   1 なら一時領域の .olean を残す（既定は報告・ログだけ残す）
#
# 手順:
#   1. DG.lean と DG/**/*.lean を空の一時領域へ複製し sha256 を記録。
#   2. import ヘッダを解析し、未解決 import・循環・入口 DG から未到達を検出。
#   3. 空の出力ディレクトリを LEAN_PATH の先頭に置き（元の .lake/build は入れない）、
#      .lake/packages の mathlib 等のビルド済み依存だけを後ろに置いて依存順にビルド。
#      失敗モジュールの下流だけを BLOCKED にし、独立な枝は続行する。
#   4. コメント・文字列を除いたソースで sorry/admit/axiom 等を検索し、Lean の警告も集計。
#   5. ビルドできた全モジュールを import する監査ファイルを一時領域に生成し、
#      DG 由来の全宣言の公理、DG.main : DG.MainStatement の有無・型・#print axioms、
#      MainStatement を結論とする条件付き宣言、B4 の P_eq_K を検査。
#   6. 原本を再ハッシュし、変更があれば変更ファイルとその逆依存だけを再ビルドして再確認。
# 終了コード: 0 は全モジュール成功・違反なし・DG.main が無条件に成立した場合のみ。
set -eu
HERE=$(cd "$(dirname "$0")/.." && pwd)
LEAN_BIN="${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean}"
PKGS="$HERE/.lake/packages"
WORK=$(mktemp -d "${TMPDIR:-/tmp}/dg-build-all.XXXXXX")
export HERE LEAN_BIN PKGS WORK
exec python3 -I - "$@" <<'PY'
import hashlib, json, os, re, shutil, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(os.environ['HERE']).resolve()
LEAN = Path(os.environ['LEAN_BIN'])
PKGS = Path(os.environ['PKGS']).resolve()
WORK = Path(os.environ['WORK'])
JOBS = max(1, min(4, int(os.environ.get('DG_JOBS', '1'))))
ROUNDS = max(1, int(os.environ.get('DG_ROUNDS', '3')))
TIMEOUT = int(os.environ.get('DG_TIMEOUT', '3600'))
KEEP = os.environ.get('DG_KEEP_BUILD') == '1'
ENTRY = 'DG'
STD_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
OUT = WORK / 'out'          # 空の出力ディレクトリ（LEAN_PATH 先頭）
LOGS = WORK / 'logs'
OUT.mkdir(); LOGS.mkdir()
report_lines = []

def say(s=''):
    print(s, flush=True)
    report_lines.append(s)

# ---------- 環境 ----------
libs = sorted(p.resolve() for p in PKGS.glob('*/.lake/build/lib/lean') if p.is_dir())
if not LEAN.exists():
    say(f'FATAL lean not found: {LEAN}'); sys.exit(2)
if not libs:
    say(f'FATAL no prebuilt packages under {PKGS} (run `lake exe cache get` first)'); sys.exit(2)
own_build = (HERE / '.lake' / 'build').resolve()
assert all(own_build not in p.parents for p in libs)
LEAN_PATH = os.pathsep.join([str(OUT)] + [str(p) for p in libs])
ENV = dict(os.environ, LEAN_PATH=LEAN_PATH)
ENV.pop('LEAN_SRC_PATH', None)
ver = subprocess.run([LEAN, '--version'], capture_output=True, text=True).stdout.strip()
say(f'# DG build-all  {time.strftime("%Y-%m-%d %H:%M:%S")}')
say(f'work dir : {WORK}')
say(f'lean     : {ver}')
if 'version 4.19.0' not in ver:
    say('FATAL Lean 4.19.0 ではない'); sys.exit(2)
manifest = PKGS.parent.parent / 'lake-manifest.json'
try:
    rev = next(p['rev'] for p in json.loads(manifest.read_text())['packages'] if p['name'] == 'mathlib')
    say(f'mathlib  : manifest rev {rev}')
except Exception as e:
    say(f'mathlib  : manifest 読取失敗 ({e})')
say(f'LEAN_PATH: <tmp out> + {len(libs)} package libs (own .lake/build excluded)')
say(f'jobs     : {JOBS} lean process(es), each -j 1')

# ---------- ソースと import ----------
def source_files():
    files = {}
    if (HERE / 'DG.lean').exists():
        files['DG'] = HERE / 'DG.lean'
    for p in sorted((HERE / 'DG').rglob('*.lean')):
        rel = p.relative_to(HERE).with_suffix('')
        files['.'.join(rel.parts)] = p
    return files

def sha(p):
    try:
        return hashlib.sha256(p.read_bytes()).hexdigest()
    except FileNotFoundError:
        return None

def strip_code(text):
    """コメントと文字列リテラルを空白に置換（行番号は保持）。"""
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        c = text[i]
        if depth:
            if text.startswith('/-', i): depth += 1; out.append('  '); i += 2; continue
            if text.startswith('-/', i): depth -= 1; out.append('  '); i += 2; continue
            out.append('\n' if c == '\n' else ' '); i += 1; continue
        if text.startswith('/-', i): depth = 1; out.append('  '); i += 2; continue
        if text.startswith('--', i):
            j = text.find('\n', i); j = n if j < 0 else j
            out.append(' ' * (j - i)); i = j; continue
        if c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == '\\' else 1
            seg = text[i:j + 1]
            out.append('"' + re.sub(r'[^\n]', ' ', seg[1:-1]) + '"' if len(seg) > 1 else seg); i = j + 1; continue
        out.append(c); i += 1
    return ''.join(out)

def parse_imports(code):
    toks = code.split()
    kw = {'noncomputable', 'namespace', 'open', 'section', 'set_option', 'universe', 'variable',
          'theorem', 'def', 'lemma', 'example', 'structure', 'abbrev', 'instance', 'end', 'macro',
          'syntax', 'attribute', 'class', 'inductive', 'axiom', 'private', 'protected', 'import'}
    imps, k = [], 1 if toks[:1] == ['prelude'] else 0
    while k < len(toks) and toks[k] == 'import':
        k += 1
        while k < len(toks) and toks[k] not in kw and re.fullmatch(r"[A-Za-z_\u00ab][\w.\u00ab\u00bb']*", toks[k]):
            imps.append(toks[k].replace('\u00ab', '').replace('\u00bb', '')); k += 1
    return imps

def ext_olean(mod):
    rel = Path(*mod.split('.')).with_suffix('.olean')
    return any((lib / rel).exists() for lib in libs)

BAD = [  # (pattern, severity)
    (r'\bsorry\b', 'sorry'), (r'\badmit\b', 'admit'), (r'\bsorryAx\b', 'sorryAx'),
    (r'(?m)^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*axiom\b', 'axiom'),
    (r'\bunsafe\b', 'unsafe'), (r'\bpartial\b', 'partial'), (r'\bnative_decide\b', 'native_decide'),
    (r'\bimplemented_by\b', 'implemented_by'), (r'\bextern\b', 'extern'), (r'\bofReduceBool\b', 'ofReduceBool'),
    (r'\bdebug\.skipKernelTC\b', 'skipKernelTC'), (r'\bopaque\b', 'opaque'),
]

def analyse(files):
    info = {}
    for m, p in files.items():
        text = p.read_text()
        code = strip_code(text)
        hits = []
        for pat, tag in BAD:
            for mo in re.finditer(pat, code):
                hits.append((tag, code.count('\n', 0, mo.start()) + 1))
        info[m] = dict(imports=parse_imports(code), hits=hits)
    return info

def graph_checks(files, info):
    unresolved, edges = {}, {}
    for m in files:
        ds = []
        for d in info[m]['imports']:
            if d == 'DG' or d.startswith('DG.'):
                if d in files: ds.append(d)
                else: unresolved.setdefault(m, []).append(d)
            elif not ext_olean(d):
                unresolved.setdefault(m, []).append(d)
        edges[m] = ds
    # Tarjan SCC
    idx, low, st, on, sccs, c = {}, {}, [], set(), [], [0]
    sys.setrecursionlimit(10000)
    def sc(v):
        idx[v] = low[v] = c[0]; c[0] += 1; st.append(v); on.add(v)
        for w in edges[v]:
            if w not in idx: sc(w); low[v] = min(low[v], low[w])
            elif w in on: low[v] = min(low[v], idx[w])
        if low[v] == idx[v]:
            comp = []
            while True:
                w = st.pop(); on.discard(w); comp.append(w)
                if w == v: break
            sccs.append(comp)
    for v in sorted(edges):
        if v not in idx: sc(v)
    cyc = {v for comp in sccs if len(comp) > 1 or comp[0] in edges[comp[0]] for v in comp}
    cycles = [sorted(comp) for comp in sccs if set(comp) & cyc]
    # 到達
    reach, todo = set(), [ENTRY] if ENTRY in files else []
    while todo:
        v = todo.pop()
        if v in reach: continue
        reach.add(v); todo.extend(edges[v])
    # トポロジカル順（循環成分は除外）
    order, seen = [], set()
    def topo(v):
        if v in seen or v in cyc: return
        seen.add(v)
        for w in edges[v]: topo(w)
        order.append(v)
    for v in sorted(edges): topo(v)
    return edges, unresolved, cycles, cyc, reach, order

# ---------- ビルド ----------
def build_one(m, src_root):
    rel = Path(*m.split('.')).with_suffix('.lean')
    out = OUT / rel.with_suffix('.olean')
    out.parent.mkdir(parents=True, exist_ok=True)
    t0 = time.time()
    try:
        r = subprocess.run([str(LEAN), '-j', '1', '-o', str(out), str(rel)], cwd=src_root, env=ENV,
                           capture_output=True, text=True, timeout=TIMEOUT)
        log, rc = r.stdout + r.stderr, r.returncode
    except subprocess.TimeoutExpired as e:
        log, rc = (e.stdout or b'').decode() if isinstance(e.stdout, bytes) else (e.stdout or ''), 'timeout'
    (LOGS / f'{m}.log').write_text(log)
    errs = [l for l in log.splitlines() if ': error' in l]
    warns = [l for l in log.splitlines() if ': warning' in l]
    if rc != 0 and out.exists(): out.unlink()
    return dict(ok=(rc == 0 and not errs), rc=rc, secs=round(time.time() - t0, 1),
                errors=errs, warnings=warns, sorry_warn=[l for l in warns if "uses 'sorry'" in l])

def snapshot(files, rnd):
    root = WORK / f'src{rnd}'
    for m, p in files.items():
        dst = root / p.relative_to(HERE)
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(p, dst)
    return root

results, built_hash = {}, {}   # m -> result ; m -> hash of (own src + deps' hashes)
changed_log = []
final = None
for rnd in range(1, ROUNDS + 1):
    files = source_files()
    hashes = {m: sha(p) for m, p in files.items()}
    root = snapshot(files, rnd)
    snap = {m: root / p.relative_to(HERE) for m, p in files.items()}
    info = analyse(snap)
    edges, unresolved, cycles, cyc, reach, order = graph_checks(snap, info)
    # 入力指紋: 自ソース + 依存の指紋
    fp = {}
    def fpr(v):
        if v in fp: return fp[v]
        h = hashlib.sha256(hashes[v].encode())
        for w in sorted(edges[v]):
            h.update((fpr(w) if w not in cyc else 'cycle').encode())
        fp[v] = h.hexdigest(); return fp[v]
    for v in order: fpr(v)
    for stale in [m for m in results if m not in files]:
        results.pop(stale); built_hash.pop(stale, None)
    todo = [m for m in order if built_hash.get(m) != fp[m]]
    say(f'\n## round {rnd}: {len(files)} modules, {len(todo)} to (re)build')
    for m in todo: results.pop(m, None); built_hash.pop(m, None)
    # 依存が揃ったものから順にビルド（低並列）
    pending = list(todo)
    def state(m):
        if m in cyc: return 'CYCLE'
        if m in unresolved: return 'UNRESOLVED'
        return None
    with ThreadPoolExecutor(max_workers=JOBS) as ex:
        running = {}
        while pending or running:
            progressed = False
            for m in list(pending):
                if len(running) >= JOBS: break
                s = state(m)
                deps = edges[m]
                bad = [d for d in deps if d in cyc or (d in results and results[d]['status'] != 'OK')]
                if s or bad:
                    results[m] = dict(status=s or 'BLOCKED', blocked_by=bad, unresolved=unresolved.get(m, []))
                    built_hash[m] = fp.get(m); pending.remove(m); progressed = True; continue
                if all(d in results and results[d]['status'] == 'OK' for d in deps):
                    pending.remove(m)
                    running[m] = ex.submit(build_one, m, root); progressed = True
                    print(f'  building {m} ...', flush=True)
            done = [m for m, f in running.items() if f.done()]
            for m in done:
                r = running.pop(m).result()
                r['status'] = 'OK' if r['ok'] else 'FAIL'
                results[m] = r; built_hash[m] = fp[m]; progressed = True
                print(f'  {r["status"]:4} {m} ({r["secs"]}s, {len(r["warnings"])} warnings)', flush=True)
            if not progressed:
                time.sleep(0.5)
    for m in cyc:
        results[m] = dict(status='CYCLE', blocked_by=[], unresolved=unresolved.get(m, [])); built_hash[m] = None
    final = dict(files=files, hashes=hashes, info=info, edges=edges, unresolved=unresolved,
                 cycles=cycles, cyc=cyc, reach=reach, order=order, root=root)
    after = source_files()
    diff = sorted(m for m in set(after) | set(files) if (m in after) != (m in files) or sha(after.get(m, Path('/nonexistent'))) != hashes.get(m))
    if not diff:
        break
    changed_log.append((rnd, diff))
    say(f'入力がビルド中に変更された: {", ".join(diff)} → 再確認')
else:
    pass
unstable = bool(changed_log) and changed_log[-1][0] == rnd

# ---------- 監査ファイル ----------
F = final
ok_mods = [m for m in F['order'] if results.get(m, {}).get('status') == 'OK']
audit = WORK / 'audit'
audit.mkdir(exist_ok=True)
check_src = audit / 'DGBuildAllCheck.lean'
std = ', '.join(f'`{a}' for a in sorted(STD_AXIOMS))
check_src.write_text('\n'.join(f'import {m}' for m in ok_mods) + r'''
open Lean Elab Command Meta

def dgStd : List Name := [''' + std + r''']

def dgIsDG (env : Environment) (n : Name) : Option Name :=
  match env.getModuleIdxFor? n with
  | some i => let m := env.header.moduleNames[i.toNat]!; if m.getRoot == `DG then some m else none
  | none => none

/-- コード生成器が環境に置く補助定数（_at/_spec/_elambda 等）。カーネル項からは参照されない。 -/
def dgCompilerAux (n : Name) : Bool :=
  n.isInternal && n.components.any (fun c => match c with
    | .str _ s => s == "_at" || s.startsWith "_spec" || s.startsWith "_elambda" ||
        s.startsWith "_lambda" || s.startsWith "_closed" || s.startsWith "_redArg" ||
        s.startsWith "_cstage" || s.startsWith "_rarg" || s == "_boxed" || s == "_unsafe_rec"
    | _ => false)

def dgKind : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec" | .quotInfo _ => "quot"

run_cmd do
  let env ← getEnv
  let names := env.constants.map₁.fold (init := #[]) fun acc n ci =>
    match dgIsDG env n with | some m => acc.push (n, m, ci) | none => acc
  let aux := names.filter (fun (n, _, _) => dgCompilerAux n)
  let names := names.filter (fun (n, _, _) => !dgCompilerAux n)
  IO.println s!"DGCHECK decls {names.size}"
  IO.println s!"DGCHECK compiler_aux {aux.size}"
  for (n, m, ci) in names do
    if let .axiomInfo _ := ci then IO.println s!"DGCHECK dg_axiom {n} {m}"
  let mut st : CollectAxioms.State := {}
  for (n, _, ci) in names do
    match ci with
    | .thmInfo _ | .defnInfo _ | .opaqueInfo _ | .axiomInfo _ | .inductInfo _ =>
      st := (((CollectAxioms.collect n).run env).run st).2
    | _ => pure ()
  let bad := st.axioms.filter (fun a => !dgStd.contains a)
  IO.println s!"DGCHECK all_axioms {st.axioms.toList}"
  if !bad.isEmpty then
    let mut cnt := 0
    for (n, m, ci) in names do
      if n.isInternal then continue
      match ci with
      | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>
        let ax ← collectAxioms n
        let b := ax.filter (fun a => !dgStd.contains a)
        if !b.isEmpty && cnt < 200 then
          IO.println s!"DGCHECK bad_decl {n} {m} {b.toList}"; cnt := cnt + 1
      | _ => pure ()
  -- MainStatement を結論とする宣言（条件付きを含む）
  if env.contains `DG.MainStatement then
    for (n, m, ci) in names do
      if n.isInternal || n == `DG.MainStatement then continue
      match ci with
      | .thmInfo _ | .defnInfo _ | .axiomInfo _ | .opaqueInfo _ =>
        let body := ci.type.getForallBody
        if body == mkConst `DG.MainStatement then
          let hyps := ci.type.getForallBinderNames.length
          IO.println s!"DGCHECK main_like {n} {m} {dgKind ci} hyps={hyps}"
      | _ => pure ()
  -- DG.main
  match env.find? `DG.main with
  | none => IO.println "DGCHECK main missing"
  | some ci =>
    IO.println s!"DGCHECK main module {(dgIsDG env `DG.main).getD `none}"
    IO.println s!"DGCHECK main kind {dgKind ci}"
    IO.println s!"DGCHECK main type_syntactic {ci.type == mkConst `DG.MainStatement}"
    let tgt := mkConst `DG.MainStatement
    let de ← liftTermElabM <| isDefEq ci.type tgt
    IO.println s!"DGCHECK main type_defeq {de}"
    let pp ← liftTermElabM <| ppExpr ci.type
    IO.println s!"DGCHECK main type {pp}"
    let ax ← collectAxioms `DG.main
    IO.println s!"DGCHECK main axioms {ax.toList}"
    elabCommand (← `(#print axioms $(mkIdent `DG.main)))
  -- B4 P = K
  for (n, m, ci) in names do
    if n.isInternal then continue
    let isP := match n with | .str _ s => s == "P_eq_K" | _ => false
    if isP then
      let pp ← liftTermElabM <| ppExpr ci.type
      let ax ← collectAxioms n
      IO.println s!"DGCHECK peqk {n} {m} {dgKind ci} axioms={ax.toList} type={pp}"
''')
say('\n## audit')
r = subprocess.run([str(LEAN), '-j', '1', str(check_src)], cwd=audit, env=ENV, capture_output=True,
                   text=True, timeout=TIMEOUT)
alog = r.stdout + r.stderr
(LOGS / 'audit.log').write_text(alog)
chk = [l[len('DGCHECK '):] for l in alog.splitlines() if l.startswith('DGCHECK ')]
audit_ok = r.returncode == 0
if not audit_ok:
    say(f'監査ファイル失敗 (rc={r.returncode}): {LOGS / "audit.log"}')
    for l in alog.splitlines()[:20]: say('  ' + l)

# ---------- 報告 ----------
def ticket(m):
    t = m.split('.')[-1]
    return t if re.fullmatch(r'[A-Z]\d', t) else None

problems = []
say('\n## modules (依存順)')
counts = {}
for m in F['order'] + sorted(F['cyc']):
    res = results.get(m, {'status': '?'})
    s = res['status']; counts[s] = counts.get(s, 0) + 1
    extra = ''
    if s == 'OK':
        extra = f"{res['secs']}s warnings={len(res['warnings'])}"
    elif s == 'FAIL':
        extra = f"rc={res['rc']} errors={len(res['errors'])} log={LOGS / (m + '.log')}"
    elif s == 'BLOCKED':
        extra = 'deps: ' + ', '.join(res['blocked_by'])
    elif s == 'UNRESOLVED':
        extra = 'missing: ' + ', '.join(res['unresolved'])
    say(f'{s:10} {m:28} {"" if m in F["reach"] else "[入口から未到達] "}{extra}')
    if s == 'FAIL':
        for e in res['errors'][:6]:
            say('           ' + e.replace(str(F['root']) + '/', ''))
say('集計: ' + ', '.join(f'{k}={v}' for k, v in sorted(counts.items())))

say('\n## import graph')
say(f'循環: {F["cycles"] or "なし"}')
say(f'未解決 import: {F["unresolved"] or "なし"}')
unreach = sorted(set(F['files']) - F['reach'])
say(f'入口 {ENTRY} から到達: {len(F["reach"])}/{len(F["files"])}')
say(f'未到達: {", ".join(unreach) if unreach else "なし"}')
if F['cycles']: problems.append('import 循環')
if F['unresolved']: problems.append('未解決 import')
if unreach: problems.append(f'入口から未到達 {len(unreach)} モジュール')
if any(results[m]['status'] != 'OK' for m in results): problems.append('ビルド未成功モジュールあり')

say('\n## source scan (コメント・文字列除外)')
anyhit = False
for m in sorted(F['info']):
    for tag, line in F['info'][m]['hits']:
        anyhit = True
        say(f'  {tag:14} {F["files"][m].relative_to(HERE)}:{line}')
if not anyhit: say('  一致なし (sorry/admit/axiom/unsafe/partial/native_decide/implemented_by/extern/opaque 等)')
else: problems.append('禁止語の一致あり')
sw = [(m, l) for m, res in results.items() for l in res.get('sorry_warn', [])]
wtot = sum(len(res.get('warnings', [])) for res in results.values())
say(f'Lean 警告総数: {wtot}' + (f"（内 sorry 使用 {len(sw)}）" if sw else ''))
for m, l in sw: say(f'  sorry warning: {m}: {l.replace(str(F["root"]) + "/", "")}')
if sw: problems.append('sorry 警告')

say('\n## axioms / DG.main')
kv = {}
for l in chk:
    k, _, v = l.partition(' ')
    kv.setdefault(k, []).append(v)
say(f'監査で import したモジュール: {len(ok_mods)}  DG 宣言数: {kv.get("decls", ["?"])[0]}'
    f'（コード生成器の補助定数 {kv.get("compiler_aux", ["?"])[0]} 件は除外）')
allax = kv.get('all_axioms', ['?'])[0]
say(f'DG 全宣言が依存する公理: {allax}')
for v in kv.get('dg_axiom', []): say(f'  DG 内の axiom 宣言: {v}'); problems.append('DG 内 axiom')
if set(re.findall(r'[\w.]+', allax)) - STD_AXIOMS: problems.append('非標準公理への依存')
for v in kv.get('bad_decl', []): say(f'  非標準公理に依存: {v}')
if kv.get('bad_decl'): problems.append('非標準公理への依存')
for v in kv.get('main_like', []): say(f'  MainStatement を結論とする宣言: {v}')
mainv = {}
for v in kv.get('main', []):
    k, _, rest = v.partition(' ')
    mainv[k] = rest
main_ok = False
if 'missing' in mainv or not mainv:
    say('DG.main: 存在しない (未完)')
    problems.append('DG.main 不在')
else:
    mm = mainv.get('module', '?')
    say(f'DG.main: module={mm} kind={mainv.get("kind")} syntactic_type={mainv.get("type_syntactic")} '
        f'defeq={mainv.get("type_defeq")}')
    say(f'  type   : {mainv.get("type")}')
    say(f'  axioms : {mainv.get("axioms")}')
    axs = set(re.findall(r'[\w.]+', mainv.get('axioms', '')))
    entry_ok = results.get(ENTRY, {}).get('status') == 'OK' and mm in F['reach']
    if mainv.get('kind') != 'theorem': problems.append('DG.main が theorem でない')
    if mainv.get('type_syntactic') != 'true': problems.append('DG.main の型が DG.MainStatement と一致しない')
    if not axs <= STD_AXIOMS: problems.append('DG.main が非標準公理に依存')
    if not entry_ok: problems.append('DG.main が入口 DG から読めない')
    say(f'  theorem={mainv.get("kind") == "theorem"} 型一致={mainv.get("type_syntactic") == "true"} '
        f'標準公理のみ={axs <= STD_AXIOMS} 入口から到達={entry_ok}')
peqk = kv.get('peqk', [])
for v in peqk: say(f'P_eq_K: {v}')
if not peqk: say('P_eq_K: 見つからない'); problems.append('P_eq_K 不在')
else:
    pm = [v.split()[1] for v in peqk]
    if not any(x in F['reach'] for x in pm): problems.append('P_eq_K が入口から未到達')
aud = F['files'].get('DG.Audit')
if aud:
    reach_a, todo = set(), ['DG.Audit']
    while todo:
        v = todo.pop()
        if v in reach_a: continue
        reach_a.add(v); todo.extend(F['edges'].get(v, []))
    has_print = '#print axioms DG.main' in (F['root'] / 'DG/Audit.lean').read_text()
    say(f'DG.Audit: DG.Main を import={"DG.Main" in reach_a}  #print axioms DG.main 記載={has_print}')
    if 'DG.Main' not in reach_a or not has_print: problems.append('Audit が Main を検査していない')

say('\n## inputs')
if changed_log:
    for rnd_, diff in changed_log: say(f'round {rnd_} 中に変更: {", ".join(diff)}')
    say('最終周回でも変更が続いた: 結果は最終スナップショット時点のもの' if unstable else '最終周回は変更なし')
    if unstable: problems.append('入力が安定しない')
else:
    say('検査中の入力変更なし')
(WORK / 'hashes.txt').write_text(''.join(f'{h}  {F["files"][m].relative_to(HERE)}\n' for m, h in sorted(F['hashes'].items())))
say(f'source hashes: {WORK / "hashes.txt"}')

say('\n## verdict')
if problems:
    say('未完: ' + ' / '.join(dict.fromkeys(problems)))
else:
    say('完了: 全モジュール成功、違反なし、DG.main : DG.MainStatement が標準公理のみで成立')
(WORK / 'report.txt').write_text('\n'.join(report_lines) + '\n')
(WORK / 'report.json').write_text(json.dumps(dict(
    results={m: {k: v for k, v in r.items()} for m, r in results.items()},
    unreachable=unreach, cycles=F['cycles'], unresolved=F['unresolved'], checks=chk,
    problems=list(dict.fromkeys(problems)), changed=changed_log), ensure_ascii=False, indent=1))
if not KEEP:
    shutil.rmtree(OUT, ignore_errors=True)
print(f'report: {WORK / "report.txt"}')
sys.exit(1 if problems else 0)
PY
