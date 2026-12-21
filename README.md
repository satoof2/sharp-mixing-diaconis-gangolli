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
