# Sharp Mixing Times for the Diaconis–Gangolli Chain with Bounded Margins

[Read the paper (PDF)](main.pdf) · [LaTeX source](main.tex)

For nonnegative integer tables with prescribed positive margins bounded by a fixed $D$ and total mass $N$, the lazy unit exchange chain has worst-case total variation mixing time

$$
\Theta_D\bigl(N^3\log(N/\epsilon)\bigr),\qquad 0<\epsilon\le 1/2.
$$

The relaxation time is of order $N^3$. Sampling a pair of slots with a correction for cell multiplicities reduces the mixing time to order $N\log(N/\epsilon)$ in attempted updates.

## Reading guide

Part I presents the problem, its history, the main theorems and the role of each lemma. Part II collects the proofs. Section 8 gives the mixing and relaxation bounds, including a refined lower bound for initially repeated entries.

To build the PDF, run `tectonic main.tex`.
