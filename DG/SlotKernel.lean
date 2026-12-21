import DG.Weight

noncomputable section
open scoped BigOperators
namespace DG
variable {D : ℕ} {B : Margins D}
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable

/-- Exchange the images at two independently sampled row slots. -/
def swapMatching (σ : Matching B) (a b : RowSlot B) : Matching B :=
  (Equiv.swap a b).trans σ

/-- The empty-slot case holds with probability one. -/
def S (B : Margins D) : Kernel (Matching B) := fun σ τ =>
  if B.N = 0 then (if σ = τ then 1 else 0)
  else (if σ = τ then 1 / 2 else 0) +
    (∑ a : RowSlot B, ∑ b : RowSlot B,
      if swapMatching σ a b = τ then (1 : ℝ) else 0) /
        (2 * (B.N : ℝ)^2)

theorem swapMatching_self (σ : Matching B) (a : RowSlot B) :
    swapMatching σ a a = σ := by
  simp [swapMatching]

theorem swapMatching_involutive (σ : Matching B) (a b : RowSlot B) :
    swapMatching (swapMatching σ a b) a b = σ := by
  apply Equiv.ext
  intro x
  simp [swapMatching, Equiv.trans_apply]

theorem S_nonneg (B : Margins D) (σ τ : Matching B) : 0 ≤ S B σ τ := by
  unfold S
  split_ifs <;> positivity

theorem S_row_sum (B : Margins D) (σ : Matching B) :
    ∑ τ, S B σ τ = 1 := by
  classical
  by_cases hN : B.N = 0
  · simp [S, hN]
  · have hn : (B.N : ℝ) ≠ 0 := by exact_mod_cast hN
    simp only [S, hN, if_false, Finset.sum_add_distrib, div_eq_mul_inv]
    rw [← Finset.sum_mul]
    have hcount :
        (∑ τ : Matching B, ∑ a : RowSlot B, ∑ b : RowSlot B,
          if swapMatching σ a b = τ then (1 : ℝ) else 0) = (B.N : ℝ)^2 := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Matching B)))]
      have hr : (∑ i, (B.r i : ℝ)) = (B.N : ℝ) := by exact_mod_cast B.r_sum
      simp [pow_two, hr]
    rw [hcount]
    simp
    field_simp
    ring

theorem S_markov (B : Margins D) : IsMarkov (S B) := fun σ =>
  ⟨S_nonneg B σ, S_row_sum B σ⟩
theorem swapMatching_eq_iff (σ τ : Matching B) (a b : RowSlot B) :
    swapMatching σ a b = τ ↔ swapMatching τ a b = σ := by
  constructor <;> intro h
  · rw [← h, swapMatching_involutive]
  · rw [← h, swapMatching_involutive]

theorem S_symm (B : Margins D) (σ τ : Matching B) : S B σ τ = S B τ σ := by
  unfold S
  simp only [swapMatching_eq_iff σ τ, eq_comm]

theorem S_lazy (B : Margins D) (σ : Matching B) : 1 / 2 ≤ S B σ σ := by
  unfold S
  by_cases h : B.N = 0
  · simp [h]
    norm_num
  · simp only [h, if_false, if_true]
    have hn : 0 ≤
        (∑ a : RowSlot B, ∑ b : RowSlot B,
          if swapMatching σ a b = σ then (1 : ℝ) else 0) / (2 * (B.N : ℝ)^2) := by
      positivity
    exact le_add_of_nonneg_right hn
end DG
