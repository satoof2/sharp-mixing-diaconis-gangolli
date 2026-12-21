import DG.SlotKernel

noncomputable section
open scoped BigOperators
namespace DG
section Finite
variable {α β : Type*} [Fintype α] [Fintype β]
  [DecidableEq β]

def pushforward (f : α → β) (μ : α → ℝ) (y : β) : ℝ :=
  ∑ x, if f x = y then μ x else 0

theorem pushforward_prob (f : α → β) (μ : α → ℝ) (hμ : Prob μ) :
    Prob (pushforward f μ) := by
  constructor
  · intro y
    apply Finset.sum_nonneg
    intro x _
    dsimp
    split_ifs
    · exact hμ.1 x
    · exact le_refl 0
  · unfold pushforward
    rw [Finset.sum_comm]
    simpa using hμ.2

theorem E_pushforward (f : α → β) (μ : α → ℝ) (g : β → ℝ) :
    E (pushforward f μ) g = E μ (fun x => g (f x)) := by
  unfold E pushforward
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [ite_mul, zero_mul]
  simp

def Stationary (μ : α → ℝ) (H : Kernel α) : Prop :=
  ∀ y, ∑ x, μ x * H x y = μ y

theorem symmetric_uniform_stationary (H : Kernel α) (hH : IsMarkov H)
    (hs : ∀ x y, H x y = H y x) : Stationary π H := by
  intro y
  simp only [π, ← Finset.mul_sum]
  have hcol : ∑ x, H x y = 1 := by
    simp_rw [hs _ y]
    exact (hH y).2
  rw [hcol, mul_one]

theorem E_stationary_act (μ : α → ℝ) (H : Kernel α) (h : Stationary μ H)
    (g : α → ℝ) : E μ (act H g) = E μ g := by
  unfold E act
  simp only [E, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.sum_mul, h y]
end Finite

variable {D : ℕ}
theorem S_stationary (B : Margins D) : Stationary (u B) (S B) :=
  symmetric_uniform_stationary (S B) (S_markov B) (S_symm B)

theorem S_preserves_expectation (B : Margins D) (g : Matching B → ℝ) :
    E (u B) (act (S B) g) = E (u B) g :=
  E_stationary_act (u B) (S B) (S_stationary B) g

theorem projected_ν_prob (B : Margins D) : Prob (pushforward X (ν B)) :=
  pushforward_prob X (ν B) (ν_prob B)

theorem projected_ν_expectation (B : Margins D) (g : Ω B → ℝ) :
    E (pushforward X (ν B)) g = E (ν B) (fun σ => g (X σ)) :=
  E_pushforward X (ν B) g
def fiberCard {B : Margins D} (x : Ω B) : ℕ :=
  (Finset.univ.filter fun σ : Matching B => X σ = x).card

theorem projected_ν_mass (B : Margins D) (x : Ω B) :
    pushforward X (ν B) x =
      (fiberCard x : ℝ) * ((Fintype.card (Matching B) : ℝ)⁻¹ * W x / Z B) := by
  classical
  unfold pushforward
  have h (σ : Matching B) :
      (if X σ = x then ν B σ else 0) =
      if X σ = x then (Fintype.card (Matching B) : ℝ)⁻¹ * W x / Z B else 0 := by
    by_cases hx : X σ = x
    · simp [hx, ν, u, π]
    · simp [hx]
  simp_rw [h]
  rw [← Finset.sum_filter]
  simp [fiberCard]

end DG
