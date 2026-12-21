# DG Lean 第一段階の実装記録

## 再現
リポジトリルートで:
```sh
sh sharp-mixing-diaconis-gangolli/lean/build.sh
```
Lean 4.19.0 を ~/.elan/toolchains から使用。LEAN_BIN で上書き可能。
既存 paper-rapid-mixing/lean/.lake/packages のビルド済み依存を相対パスで読み取る。
既存パッケージを更新・ビルドしない。ネットワーク・git は使用しない。
lakefile.toml はライブラリ宣言のみ。単独の lake build は未対応であり、
依存解決を実行せず build.sh を使用する。依存を自己完結して固定する作業は未完了。
兄弟 manifest が記録する mathlib rev:
c44e0c8ee63ca166450922a373c7409c5d26b00b。
実チェックアウトとの git による照合は実施していない。

## 実装
Core: Margins、有限状態空間 Ω、自然数表との naturalEquiv、
長方形・符号付き交換・合法性・Adj・degree、KF/K/Q、
核の行列冪・作用・確率・一様関数・期待値・分散・エントロピー・Dir、
TV・初到達・混合時間・平均ゼロ固有値集合と緩和時間、
密度・等質量・Φ、T/W、スロットと全単射・slotTable。
Spec: 定数束、MainBounds、FixedStart、MainStatement。
主定理の結論は Prop の定義であり、証明した定理ではない。
空状態空間や到達不能時の全域定義の値に確率論的意味を主張しない。
HitExists、非空性、スペクトルの最大元存在等は後続証明が必要。

## 検証結果 (2026-12-21)
build.sh: 終了コード 0、Lean 4.19.0、警告なし。
Core → Spec → Audit と入口 DG のコンパイル成功。
Ω の Fintype 合成成功。
naturalEquiv / K / MainStatement の公理検査:
propext、Classical.choice、Quot.sound のみ。
禁止宣言・未証明プレースホルダーのソース検索は一致なし。
DG 内の import グラフは非循環。Spec は Core のみ import。

## 残課題
第一段階の全受入条件を満たした状態ではない。
- 提案分布 P の定義、退化した R=0 の取り扱い、P=K の仕様。
- slotTable の周辺和証明と Ω への射影 X、u/S/ν/Z の共通定義。
- 中間補題 (tail/decay/overlap/residual 等) の Prop 仕様と定数束の整備。
- N=2 の状態数・遷移確率・繊維の具体例。
- RHM の import 閉包・スペクトル API とライセンスの照合・最小移植試験。
- 公開 PaperLib 索引の照合 (今回は外部調査を実施していない)。
- 自己完結した固定ローカル依存による Lake ビルド、空のビルド領域からの再検証。
- B 以降の確率性・対称性・連結性・各評価と主定理の証明。
