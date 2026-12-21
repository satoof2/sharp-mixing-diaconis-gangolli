# 重み・確率性の検証記録

今回新規作成: DG/Weight.lean、DG/WeightAudit.lean、build-weight.sh、本記録。
以前から存在するファイルは変更していない。

証明済み:
- W_pos / W_one_le: 階乗積 W は正、かつ 1 以上。
- uniform_prob: 非空有限型上の一様関数 π は確率分布。
- u_prob: 全単射上一様分布 u の確率性。
- Z_one_le / Z_pos: 正規化定数 Z は 1 以上、特に正。
- ν_prob: 重み付き関数 ν は非負かつ総和 1。
- omega_uniform_prob: 表上一様関数 π の確率性。

再現 (リポジトリルート):
sh sharp-mixing-diaconis-gangolli/lean/build-weight.sh

前提: Core と SlotContract のビルド成果物が存在すること。
必要なら、依存側の build.sh、build-slots.sh を先に実行する。
Lean 4.19.0 と既存ローカル mathlib のコンパイル済み依存のみ使用。
ビルド終了コード 0、警告なし。
全8定理の公理検査は propext / Classical.choice / Quot.sound のみ。
禁止トークン検索は一致なし (rg 終了コード 1)。
入口 DG.lean の変更は行わず、追加モジュールを独立に検証。

残課題:
X の全射、繊維公式、ν の射影が π と等しいこと、
置換核 S、提案分布 P、具体例と中間定理仕様。
今回の確率性証明は X の全射や繊維公式を仮定していない。
