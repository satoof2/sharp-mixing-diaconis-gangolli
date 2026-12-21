# 繊維公式からの帰結

新規ファイル:
DG/FiberConsequences.lean、DG/FiberConsequencesAudit.lean、
build-fiber-consequences.sh、本記録。
以前から存在するファイルは変更していない。

marginWeight B = (∏ i, r_i!) (∏ j, c_j!) を実数上で定義し、正値性を証明。
FiberWeight B は ∀ x, fiberCard x × W x = marginWeight B という Prop 定義。
この Prop の証明は未実装であり、公理として宣言していない。

明示的な仮定 h : FiberWeight B の下で証明:
- 全ての x に対して fiberCard x > 0。
- X の全射性。
- pushforward X (ν B) = π。

依存の循環はない。一様性の証明は projected_ν_mass に繊維公式を代入して
全点の質量が一定であることを示し、既証明の総和1と Ω の非空性で
その定数を card(Ω)⁻¹ と同定している。

検証:
sh sharp-mixing-diaconis-gangolli/lean/build-fiber-consequences.sh
先行モジュール (Core ～ Pushforward) のビルド成果物が必要。
Lean 4.19.0 + 既存ローカル mathlib、終了コード0、警告なし。
4定理の公理検査は propext / Classical.choice / Quot.sound のみ。
禁止トークン検索は一致なし (rg 終了コード1)。
監査では FiberWeight の定義と条件付き定理の型も表示する。

残課題:
C 担当相当の階乗繊維公式を証明して h を解消すること。
したがって無条件の全射性・射影一様性が完成したとは扱わない。
S と Q の比較、提案分布 P、具体例、中間定理仕様なども未完了。
