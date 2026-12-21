# スロット共通契約の追加

既存ファイルは変更せず SlotContract.lean / SlotAudit.lean / build-slots.sh を追加。

実装・証明:
- slotTable_row / slotTable_col / slotTable_valid: 射影表の周辺和。
- X / cell_X: Matching から Ω への射影と成分の仕様。
- u / Z / ν: 一様重み、正規化定数、重み付き分布の関数定義。
- card_rowSlot / card_colSlot: 両スロット集合の濃度は N。
- canonicalMatching / omega_nonempty: 全単射の構成と Ω の非空性。

検証 (Lean 4.19.0、既存ローカル mathlib):
sh sharp-mixing-diaconis-gangolli/lean/build-slots.sh
コンパイル・公理検査成功。警告なし。
公理は propext / Classical.choice / Quot.sound のみ。
禁止トークン検索は一致なし (rg の終了コード 1 は一致なしを示す)。

前提: 前回 build.sh により DG.Core.olean が生成済みであること。
入口 DG.lean と既存 Core/Spec は変更していない。追加モジュールは独立ビルド対象。

残課題:
X の全射、繊維の階乗公式、Z の正値性と ν の確率性・射影、
置換核 S、提案分布 P、具体例、中間定理の Prop 仕様。
u/Z/ν の定義だけでは確率性等を主張していない。
README.md の残課題は前回時点の記録であり、今回の進捗は本ファイルを参照。
