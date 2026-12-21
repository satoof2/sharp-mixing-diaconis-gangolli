# 置換核 S の実装

追加: DG/SlotKernel.lean、DG/SlotKernelAudit.lean、build-slot-kernel.sh、本記録。
以前から存在するファイルは変更していない。

S は Matching B 上の核。N>0 では確率 1/2 で保留し、残りで
RowSlot B から独立一様に2位置を復元抽出、その像を交換する。
同じ位置の抽出も含む。N=0 では恒等核とする。

証明:
swapMatching_self / swapMatching_involutive / swapMatching_eq_iff、
S_nonneg / S_row_sum / S_markov / S_symm / S_lazy。
S_lazy は対角成分が 1/2 以上であるという主張。

検証手順:
sh sharp-mixing-diaconis-gangolli/lean/build-slot-kernel.sh
依存 Core / SlotContract / Weight のビルド済み成果物が必要。
Lean 4.19.0 と既存ローカル mathlib を使用。
コンパイル成功、警告なし。禁止トークンの検索は一致なし。
監査対象8定理の公理一覧はビルド時に表示する。
入口 DG.lean は変更せず独立モジュールとして検証。

残課題:
X の全射、繊維公式、ν の射影が π であること、
S と表上の Q の比較、提案分布 P、具体例と中間定理仕様。
