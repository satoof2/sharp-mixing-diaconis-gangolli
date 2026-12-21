# 射影と定常性

新規ファイル: DG/Pushforward.lean、DG/PushforwardAudit.lean、
build-pushforward.sh、本記録。以前から存在するファイルは変更していない。

証明:
- pushforward_prob: 有限型間の射影は確率性を保つ。
- E_pushforward: 射影分布での期待値は合成関数の期待値。
- symmetric_uniform_stationary: 対称確率核の一様分布は定常。
- E_stationary_act: 定常分布での期待値は核の作用で不変。
- S_stationary / S_preserves_expectation: 上記の S と u への適用。
- projected_ν_prob / projected_ν_expectation: ν の射影への適用。
- projected_ν_mass: 射影後の点 x の質量は
  fiberCard x × (card(Matching B)⁻¹ × W x / Z B)。

fiberCard は X の繊維を有限集合として数えたもの。
射影後の分布が一様であることはまだ証明していない。
残課題は X の全射、fiberCard x × W x が周辺和のみで決まる階乗積
であるという繊維公式、それによる一様性、S と Q の比較、提案分布 P 等。

検証:
sh sharp-mixing-diaconis-gangolli/lean/build-pushforward.sh
Core / SlotContract / Weight / SlotKernel のビルド済み成果物が必要。
Lean 4.19.0 と既存ローカル mathlib を使用、終了コード 0、警告なし。
全9定理の公理は propext / Classical.choice / Quot.sound のみ。
禁止トークン検索は一致なし (rg 終了コード 1)。
入口 DG.lean は変更せず、追加モジュールを独立に検証した。
