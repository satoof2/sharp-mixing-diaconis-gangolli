import DG.Pushforward

noncomputable section
open scoped BigOperators
namespace DG
variable {D : ℕ}

/-- The margin-dependent factorial product in the fiber counting formula. -/
def marginWeight (B : Margins D) : ℝ :=
  (∏ i, ((B.r i).factorial : ℝ)) * ∏ j, ((B.c j).factorial : ℝ)

/-- A statement to be proved by counting fibers; not an assumption of Core. -/
def FiberWeight (B : Margins D) : Prop :=
  ∀ x : Ω B, (fiberCard x : ℝ) * W x = marginWeight B

theorem marginWeight_pos (B : Margins D) : 0 < marginWeight B := by
  unfold marginWeight
  apply mul_pos
  · apply Finset.prod_pos
    intro i _
    exact_mod_cast Nat.factorial_pos (B.r i)
  · apply Finset.prod_pos
    intro j _
    exact_mod_cast Nat.factorial_pos (B.c j)

theorem fiberCard_pos_of_fiberWeight (B : Margins D) (h : FiberWeight B)
    (x : Ω B) : 0 < fiberCard x := by
  have hp : (0 : ℝ) < (fiberCard x : ℝ) * W x := by
    rw [h x]
    exact marginWeight_pos B
  have hc : (0 : ℝ) < (fiberCard x : ℝ) :=
    (mul_pos_iff_of_pos_right (W_pos x)).mp hp
  exact_mod_cast hc

theorem X_surjective_of_fiberWeight (B : Margins D) (h : FiberWeight B) :
    Function.Surjective (@X D B) := by
  intro x
  have hf : (Finset.univ.filter fun σ : Matching B => X σ = x).Nonempty :=
    Finset.card_pos.mp (fiberCard_pos_of_fiberWeight B h x)
  obtain ⟨σ, hσ⟩ := hf
  exact ⟨σ, (Finset.mem_filter.mp hσ).2⟩

theorem projected_ν_eq_uniform_of_fiberWeight (B : Margins D) (h : FiberWeight B) :
    pushforward X (ν B) = (π : Ω B → ℝ) := by
  let c : ℝ := marginWeight B / ((Fintype.card (Matching B) : ℝ) * Z B)
  have hm (x : Ω B) : pushforward X (ν B) x = c := by
    rw [projected_ν_mass]
    calc
      (fiberCard x : ℝ) * ((Fintype.card (Matching B) : ℝ)⁻¹ * W x / Z B) =
          ((fiberCard x : ℝ) * W x) /
            ((Fintype.card (Matching B) : ℝ) * Z B) := by
              simp only [div_eq_mul_inv, mul_inv_rev]
              ring
      _ = c := by rw [h x]
  have hsum : (Fintype.card (Ω B) : ℝ) * c = 1 := by
    have hs := (projected_ν_prob B).2
    simpa only [hm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hs
  have hn : (Fintype.card (Ω B) : ℝ) ≠ 0 := by
    letI : Nonempty (Ω B) := omega_nonempty B
    exact_mod_cast Nat.ne_of_gt (Fintype.card_pos)
  have hc : c = (Fintype.card (Ω B) : ℝ)⁻¹ := by
    apply (mul_left_cancel₀ hn)
    rw [hsum, mul_inv_cancel₀ hn]
  funext x
  rw [hm, hc]
  rfl
end DG
