# 無条件のスロット射影全射性

新規ファイル:
DG/SlotSurjection.lean、DG/SlotSurjectionAudit.lean、
build-slot-surjection.sh、本記録。
以前から存在するファイルは変更していない。

構成:
各行の r_i 個のスロットと Σ_j Fin(x_ij) を、行和の等式から同一視する。
各列について Σ_i Fin(x_ij) と c_j 個のスロットを同一視する。
二つの同一視をセルスロットの転置で接続し matchingOfTable x を作る。
有限型の同一視には Classical.choice に基づく equivOfCardEq を使用する。

証明済み:
- slotTable_matchingOfTable: 構成した全単射の表は各セルで x と一致。
- X_matchingOfTable: X (matchingOfTable x) = x。
- X_surjective: 全射性。FiberWeight 等の追加仮定はない。
- card_matching: 全単射集合の濃度は N!。
- card_omega_le_factorial: 表の状態数は N! 以下。

依存は SlotContract のみ (およびその推移依存)。
FiberConsequences や未証明の繊維公式には依存していない。
以前の記録の「全射性が未完了」は本追加で解消した。
階乗による繊維公式と無条件の射影一様性は引き続き未完了。

検証:
sh sharp-mixing-diaconis-gangolli/lean/build-slot-surjection.sh
Core / SlotContract のビルド済み成果物が必要。
Lean 4.19.0 と既存ローカル mathlib、終了コード0、警告なし。
公開構成・定理10宣言の公理は propext / Classical.choice / Quot.sound のみ。
禁止トークン検索は一致なし (rg 終了コード1)。
入口 DG.lean は変更せず独立モジュールとして検証。

次の主要課題:
繊維数 × W = 周辺和の階乗積の証明、射影一様性の仮定解消。
ほかに指定セルを正にする全単射、S と Q の比較、提案分布 P 等。
