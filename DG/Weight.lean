import DG.SlotContract
import Mathlib.Tactic.Positivity

noncomputable section
open scoped BigOperators
namespace DG
variable {D : ℕ} {B : Margins D}

theorem W_pos (x : Ω B) : 0 < W x := by
  unfold W
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j _
  exact_mod_cast Nat.factorial_pos (cell x i j)

theorem W_one_le (x : Ω B) : 1 ≤ W x := by
  have h : 0 < ∏ i, ∏ j, (cell x i j).factorial :=
    Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ => Nat.factorial_pos (cell x i j)))
  have h' := Nat.succ_le_of_lt h
  unfold W
  exact_mod_cast h'

theorem uniform_prob {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] :
    Prob (π : α → ℝ) := by
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  constructor
  · intro x
    exact le_of_lt (inv_pos.mpr hc)
  · simp [π, mul_inv_cancel₀ (ne_of_gt hc)]

theorem u_prob (B : Margins D) : Prob (u B) := by
  letI : Nonempty (Matching B) := ⟨canonicalMatching B⟩
  exact uniform_prob

theorem Z_one_le (B : Margins D) : 1 ≤ Z B := by
  rw [← (u_prob B).2]
  unfold Z E
  apply Finset.sum_le_sum
  intro σ _
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (W_one_le (X σ)) ((u_prob B).1 σ)

theorem Z_pos (B : Margins D) : 0 < Z B :=
  lt_of_lt_of_le zero_lt_one (Z_one_le B)

theorem ν_prob (B : Margins D) : Prob (ν B) := by
  constructor
  · intro σ
    exact div_nonneg (mul_nonneg ((u_prob B).1 σ) (le_of_lt (W_pos (X σ))))
      (le_of_lt (Z_pos B))
  · unfold ν
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    change Z B * (Z B)⁻¹ = 1
    exact mul_inv_cancel₀ (ne_of_gt (Z_pos B))

theorem omega_uniform_prob (B : Margins D) : Prob (π : Ω B → ℝ) := by
  letI : Nonempty (Ω B) := omega_nonempty B
  exact uniform_prob
end DG
