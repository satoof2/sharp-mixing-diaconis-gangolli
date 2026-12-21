import DG.Core

noncomputable section
namespace DG

structure Constants where
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  ordered : lower ≤ upper
  threshold : ℕ

def MainBounds (D : ℕ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∃ N₀ : ℕ,
    ∀ B : Margins D, N₀ ≤ B.N →
      (a * n B ^ 3 ≤ tRel (K B) ∧ tRel (K B) ≤ b * n B ^ 3) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
        a * n B ^ 3 * Real.log (n B / ε) ≤ (tMix (K B) ε : ℝ) ∧
        (tMix (K B) ε : ℝ) ≤ b * n B ^ 3 * Real.log (n B / ε)

def FixedStart (D : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₁ : ℕ, ∀ B : Margins D, N₁ ≤ B.N →
      ∀ x : Ω B, scale B * (Real.log (n B) - C) ≤
        (tHit (K B) x ε : ℝ)

def MainStatement : Prop := ∀ D : ℕ, 0 < D → MainBounds D ∧ FixedStart D
end DG
