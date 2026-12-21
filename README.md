# Sharp Mixing Times for the Diaconis–Gangolli Chain with Bounded Margins

[English PDF](main.pdf) · [English LaTeX source](main.tex)

**周辺和が有界な分割表における Diaconis–Gangolli 連鎖の混合時間の最適オーダー**

[日本語版PDF](main-ja.pdf) · [日本語版LaTeXソース](main-ja.tex)

日本語版と英語版のページ構成は共通です。1〜3ページに問題設定・研究史・主結果と各補題の解説、4〜18ページに証明、19ページに参考文献を収録しています。

For nonnegative integer tables with prescribed positive margins bounded by a fixed $D$ and total mass $N$, the lazy unit exchange chain has worst-case total variation mixing time

$$
\Theta_D\bigl(N^3\log(N/\epsilon)\bigr),\qquad 0<\epsilon\le 1/2.
$$

The relaxation time is of order $N^3$. Sampling a pair of slots with a correction for cell multiplicities reduces the mixing time to order $N\log(N/\epsilon)$ in attempted updates.

## Reading guide

Part I presents the problem, its history, the main theorems and the role of each lemma. Part II collects the proofs. Section 8 gives the mixing and relaxation bounds, including a refined lower bound for initially repeated entries.

| Pages | Topic |
|---|---|
| 1–3 | Problem, history, results and interpretation |
| 4–5 | Proposal probabilities and equilibrium tails |
| 6–7 | Entropy on permutations |
| 8–11 | Transfer to uniform tables and control of the weight error |
| 12–13 | Truncation and contraction of unmatched mass |
| 14–15 | Upper bounds and the cost of high accuracy |
| 16–18 | Survival probabilities and the multiplicity lower bound |
| 19 | References |

To build the English PDF, run `tectonic main.tex`.

日本語版は `tectonic main-ja.tex` で生成できます。日本語フォントには、ヒラギノ明朝 ProN とヒラギノ角ゴシック W6、または Noto Serif CJK JP と Noto Sans CJK JP を使います。

## Lean formalization

The Lean 4 development lives in `DG.lean` and `DG/`. The entry module `DG` imports `DG.Core` (definitions), `DG.Spec` (the statement `DG.MainStatement`), `DG.Main` (the theorem `DG.main : DG.MainStatement`) and `DG.Audit` (type and axiom checks).

| File | Content |
|---|---|
| `lean-toolchain` | Lean `v4.19.0` |
| `lakefile.toml` | Package `dg`, library `DG`, dependency on mathlib `v4.19.0` |
| `lake-manifest.json` | Pinned revisions: mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` and its transitive dependencies |

### Build

Install [elan](https://github.com/leanprover/elan), then run from the repository root:

```sh
lake exe cache get
lake build
```

`lake exe cache get` downloads prebuilt mathlib files for the pinned revision. `lake build` compiles every module under `DG/`, including the `*Audit` modules that `DG.lean` does not import.

To check the axioms of the main theorem, run:

```sh
lake env lean DG/Audit.lean
```

### Audit script

`scripts/audit.sh` rebuilds all `DG` modules from a copy of the sources in a temporary directory. It checks the import graph, searches the sources for `sorry`, `admit` and `axiom`, collects warnings, and prints the axioms of every `DG` declaration and of `DG.main`. It reads the dependencies built by Lake under `.lake/packages`, so it must be run after `lake exe cache get` and `lake build`:

```sh
sh scripts/audit.sh
```

`docs/lean-history/` contains the development notes and the earlier build scripts. Those scripts expect the old directory layout and do not run from this repository.

### Lean 版（日本語）

Lean 4 による形式化は `DG.lean` と `DG/` にあります。Lean 4.19.0 と mathlib `v4.19.0`（rev `c44e0c8ee63ca166450922a373c7409c5d26b00b`）を、推移依存を含めて `lake-manifest.json` で固定しています。リポジトリルートで `lake exe cache get` を実行してから `lake build` を実行してください。統合検査は `sh scripts/audit.sh` で実行できます。
