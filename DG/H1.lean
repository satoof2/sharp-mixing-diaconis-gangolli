import DG.Core
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Perm

noncomputable section
set_option linter.unusedSectionVars false
open scoped BigOperators

namespace DG.H1

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Completions of the known positions `K` agreeing with the reference `σ₀`. -/
def Agree (K : Finset α) (σ₀ σ : α ≃ β) : Prop := ∀ a ∈ K, σ a = σ₀ a

/-- `b` is not yet used by the known positions. -/
def Unused (K : Finset α) (σ₀ : α ≃ β) (b : β) : Prop := ∀ a ∈ K, σ₀ a ≠ b

instance (K : Finset α) (σ₀ : α ≃ β) : DecidablePred (Agree K σ₀) := fun σ => by
  unfold Agree; infer_instance

abbrev Comp (K : Finset α) (σ₀ : α ≃ β) := {σ : α ≃ β // Agree K σ₀ σ}

/-- Completions whose value at `i` is forced to be `b`. -/
abbrev Forced (K : Finset α) (σ₀ : α ≃ β) (i : α) (b : β) :=
  {τ : α ≃ β // Agree K σ₀ τ ∧ τ i = b}

abbrev Rest (K : Finset α) := {j : α // j ∉ K}

/-- The forcing operation: swap position `i` with the position currently sent to `b`. -/
def force (i : α) (b : β) (σ : α ≃ β) : α ≃ β := (Equiv.swap i (σ.symm b)).trans σ

theorem force_apply_self (i : α) (b : β) (σ : α ≃ β) : force i b σ i = b := by
  simp [force]

theorem agree_swap {K : Finset α} {σ₀ τ : α ≃ β} {i j : α} (hi : i ∉ K) (hj : j ∉ K)
    (hτ : Agree K σ₀ τ) : Agree K σ₀ ((Equiv.swap i j).trans τ) := by
  intro a ha
  have hai : a ≠ i := fun h => hi (h ▸ ha)
  have haj : a ≠ j := fun h => hj (h ▸ ha)
  simp [Equiv.swap_apply_of_ne_of_ne hai haj, hτ a ha]

theorem symm_not_mem {K : Finset α} {σ₀ σ : α ≃ β} {b : β} (hb : Unused K σ₀ b)
    (hσ : Agree K σ₀ σ) : σ.symm b ∉ K := by
  intro h
  apply hb _ h
  rw [← hσ _ h]
  simp

theorem agree_force {K : Finset α} {σ₀ σ : α ≃ β} {i : α} {b : β} (hi : i ∉ K)
    (hb : Unused K σ₀ b) (hσ : Agree K σ₀ σ) : Agree K σ₀ (force i b σ) :=
  agree_swap hi (symm_not_mem hb hσ) hσ

/-- Forced completion and the position from which `b` was taken. -/
def forceEquiv (K : Finset α) (σ₀ : α ≃ β) (i : α) (b : β) (hi : i ∉ K)
    (hb : Unused K σ₀ b) : Comp K σ₀ ≃ Forced K σ₀ i b × Rest K where
  toFun σ := (⟨force i b σ.1, agree_force hi hb σ.2, force_apply_self i b σ.1⟩,
    ⟨σ.1.symm b, symm_not_mem hb σ.2⟩)
  invFun p := ⟨(Equiv.swap i p.2.1).trans p.1.1, agree_swap hi p.2.2 p.1.2.1⟩
  left_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    simp [force, Equiv.swap_apply_self]
  right_inv p := by
    obtain ⟨⟨τ, hτ, hτi⟩, ⟨j, hj⟩⟩ := p
    have hs : ((Equiv.swap i j).trans τ).symm b = j := by
      rw [Equiv.symm_apply_eq]
      simp [hτi]
    ext x
    · simp only [force, hs]
      simp [Equiv.swap_apply_self]
    · simp [hs]

@[simp] theorem forceEquiv_apply_fst (K : Finset α) (σ₀ : α ≃ β) (i : α) (b : β)
    (hi : i ∉ K) (hb : Unused K σ₀ b) (σ : Comp K σ₀) :
    ((forceEquiv K σ₀ i b hi hb σ).1 : α ≃ β) = force i b σ.1 := rfl

@[simp] theorem forceEquiv_apply_snd (K : Finset α) (σ₀ : α ≃ β) (i : α) (b : β)
    (hi : i ∉ K) (hb : Unused K σ₀ b) (σ : Comp K σ₀) :
    ((forceEquiv K σ₀ i b hi hb σ).2 : α) = σ.1.symm b := rfl

@[simp] theorem forceEquiv_symm_apply (K : Finset α) (σ₀ : α ≃ β) (i : α) (b : β)
    (hi : i ∉ K) (hb : Unused K σ₀ b) (τ : Forced K σ₀ i b) (j : Rest K) :
    ((forceEquiv K σ₀ i b hi hb).symm (τ, j) : α ≃ β) = (Equiv.swap i j.1).trans τ.1 := rfl

section Finite

variable [Fintype α] [Fintype β]

/-- Fibres of the forcing operation all have `|Kᶜ|` elements. -/
theorem card_fiber (K : Finset α) (σ₀ : α ≃ β) (i : α) (b : β) (hi : i ∉ K)
    (hb : Unused K σ₀ b) (τ : Forced K σ₀ i b) :
    (Finset.univ.filter fun σ : Comp K σ₀ =>
        (⟨force i b σ.1, agree_force hi hb σ.2, force_apply_self i b σ.1⟩ :
          Forced K σ₀ i b) = τ).card = Fintype.card (Rest K) := by
  classical
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun σ _ => (forceEquiv K σ₀ i b hi hb σ).2) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro σ hσ σ' hσ' h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ hσ'
    apply (forceEquiv K σ₀ i b hi hb).injective
    exact Prod.ext (hσ.trans hσ'.symm) h
  · intro j _
    refine ⟨(forceEquiv K σ₀ i b hi hb).symm (τ, j), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := congrArg Prod.fst ((forceEquiv K σ₀ i b hi hb).apply_symm_apply (τ, j))
      exact this
    · have := congrArg Prod.snd ((forceEquiv K σ₀ i b hi hb).apply_symm_apply (τ, j))
      exact this

theorem card_fiber' (K : Finset α) (σ₀ : α ≃ β) (i : α) (b : β) (hi : i ∉ K)
    (hb : Unused K σ₀ b) (τ : Forced K σ₀ i b) :
    (Finset.univ.filter fun σ : Comp K σ₀ => force i b σ.1 = τ.1).card =
      Fintype.card (Rest K) := by
  rw [← card_fiber K σ₀ i b hi hb τ]
  congr 1
  apply Finset.filter_congr
  intro σ _
  constructor
  · intro h; exact Subtype.ext h
  · intro h; exact congrArg Subtype.val h

theorem card_comp (K : Finset α) (σ₀ : α ≃ β) (i : α) (b : β) (hi : i ∉ K)
    (hb : Unused K σ₀ b) :
    Fintype.card (Comp K σ₀) = Fintype.card (Forced K σ₀ i b) * Fintype.card (Rest K) := by
  rw [Fintype.card_congr (forceEquiv K σ₀ i b hi hb), Fintype.card_prod]

/-- Every unused value at `i` is taken by the same number of completions. -/
theorem card_forced_eq (K : Finset α) (σ₀ : α ≃ β) (i : α) (b b' : β) (hi : i ∉ K)
    (hb : Unused K σ₀ b) (hb' : Unused K σ₀ b') :
    Fintype.card (Forced K σ₀ i b) = Fintype.card (Forced K σ₀ i b') := by
  have h := (card_comp K σ₀ i b hi hb).symm.trans (card_comp K σ₀ i b' hi hb')
  have hpos : 0 < Fintype.card (Rest K) := Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
  exact Nat.eq_of_mul_eq_mul_right hpos h

/-- Sum transport along the forcing equivalence. -/
theorem sum_force {M : Type*} [AddCommMonoid M] (K : Finset α) (σ₀ : α ≃ β) (i : α)
    (b : β) (hi : i ∉ K) (hb : Unused K σ₀ b) (F : (α ≃ β) → α → M) :
    ∑ σ : Comp K σ₀, F (force i b σ.1) (σ.1.symm b) =
      ∑ τ : Forced K σ₀ i b, ∑ j : Rest K, F τ.1 j.1 := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (forceEquiv K σ₀ i b hi hb) _ _ (fun σ => rfl)

theorem sum_comp_force {M : Type*} [AddCommMonoid M] (K : Finset α) (σ₀ : α ≃ β) (i : α)
    (b : β) (hi : i ∉ K) (hb : Unused K σ₀ b) (g : (α ≃ β) → M) :
    ∑ σ : Comp K σ₀, g (force i b σ.1) =
      Fintype.card (Rest K) • ∑ τ : Forced K σ₀ i b, g τ.1 := by
  rw [sum_force K σ₀ i b hi hb (fun τ _ => g τ), Finset.smul_sum]
  simp [Finset.sum_const, Finset.card_univ]

/-- Real averages: the forced average equals the uniform average of the forced function. -/
theorem avg_force (K : Finset α) (σ₀ : α ≃ β) (i : α) (b : β) (hi : i ∉ K)
    (hb : Unused K σ₀ b) (g : (α ≃ β) → ℝ) :
    (∑ τ : Forced K σ₀ i b, g τ.1) / Fintype.card (Forced K σ₀ i b) =
      (∑ σ : Comp K σ₀, g (force i b σ.1)) / Fintype.card (Comp K σ₀) := by
  rw [sum_comp_force K σ₀ i b hi hb g, card_comp K σ₀ i b hi hb, nsmul_eq_mul]
  have hpos : (0 : ℝ) < Fintype.card (Rest K) := by
    have : 0 < Fintype.card (Rest K) := Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
    exact_mod_cast this
  push_cast
  rw [mul_comm (Fintype.card (Forced K σ₀ i b) : ℝ), mul_div_mul_left _ _ hpos.ne']

/-- The forced class is the completion class of `insert i K` for a reference with value `b`. -/
theorem forced_iff (K : Finset α) (σ₀ τ₀ : α ≃ β) (i : α) (b : β)
    (h₀ : Agree K σ₀ τ₀) (hτ₀ : τ₀ i = b) (τ : α ≃ β) :
    (Agree K σ₀ τ ∧ τ i = b) ↔ Agree (insert i K) τ₀ τ := by
  constructor
  · rintro ⟨hK, hi⟩ a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rw [hi, hτ₀]
    · rw [hK a ha, h₀ a ha]
  · intro h
    refine ⟨fun a ha => ?_, ?_⟩
    · rw [h a (Finset.mem_insert_of_mem ha), h₀ a ha]
    · rw [h i (Finset.mem_insert_self i K), hτ₀]

end Finite

end DG.H1
