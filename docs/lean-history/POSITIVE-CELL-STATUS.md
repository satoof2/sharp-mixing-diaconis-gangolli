# 指定セルの正値性と繊維の非空性

追加: DG/PositiveCell.lean、DG/PositiveCellAudit.lean、
build-positive-cell.sh、本記録。
以前から存在するファイルは変更していない。

構成:
matchingThrough は既存の全単射の像に互換を合成し、任意の行スロット a
の像を指定した列スロット b にする。
matchingPositiveAt は正の周辺和から行・列の0番スロットを選び、
指定セル (i,j) を正にする全単射を作る。

証明済み:
- matchingThrough_apply: 指定したスロットの像は b。
- slotTable_matchingPositiveAt / exists_positive_cell: 指定セルが正となる表の存在。
- fiberCard_pos: 全ての表の繊維は非空 (前回の無条件全射構成を使用)。
- projected_ν_pos: ν の射影は全ての表で正。
- positiveCellMass_pos: 指定セルが正となる事象の一様確率は正。

FiberWeight や未証明の繊維公式には依存していない。
セル事象の C/N 上界や Nontrivial はまだ証明していない。

再現:
sh sharp-mixing-diaconis-gangolli/lean/build-positive-cell.sh
SlotSurjection / Pushforward とその依存のビルド成果物が必要。
Lean 4.19.0、既存ローカル mathlib、コンパイル成功、警告なし。
監査対象の構成・定理8宣言をビルド時に公理検査する。
禁止トークン検索は一致なし (rg 終了コード1)。
入口 DG.lean は変更せず独立モジュールとして検証。

主な残課題:
階乗繊維公式、射影一様性の仮定解消、セル事象の定量的評価、
S と Q の比較、提案分布 P、中間定理仕様・具体例。
