import DG.SlotSurjection
import DG.FiberConsequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open scoped BigOperators
namespace DG.C2

/-- Bijections preserving a specified label. -/
def Over {A B I : Type*} (f : A → I) (g : B → I) :=
  {e : A ≃ B // ∀ a, g (e a) = f a}

noncomputable instance {A B I : Type*} [Fintype A] [Fintype B]
    (f : A → I) (g : B → I) : Fintype (Over f g) := by
  classical
  unfold Over
  infer_instance

section Counting
variable {A B I : Type*} (f : A → I) (g : B → I)

def overFibers : Over f g ≃ (∀ i, {a // f a = i} ≃ {b // g b = i}) where
  toFun e i :=
    { toFun := fun a => ⟨e.val a, (e.property a).trans a.property⟩
      invFun := fun b => ⟨e.val.symm b, by rw [← e.property]; simpa using b.property⟩
      left_inv := fun a => Subtype.ext (e.val.symm_apply_apply a)
      right_inv := fun b => Subtype.ext (e.val.apply_symm_apply b) }
  invFun e := ⟨Equiv.ofFiberEquiv e, fun a => Equiv.ofFiberEquiv_map e a⟩
  left_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    intro a
    rfl
  right_inv e := by
    funext i
    apply Equiv.ext
    intro a
    apply Subtype.ext
    rcases a with ⟨a, ha⟩
    subst i
    rfl

variable [Fintype A] [Fintype B] [Fintype I]
local instance : DecidableEq I := Classical.decEq I
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable

theorem card_over (h : ∀ i, Nat.card {a // f a = i} = Nat.card {b // g b = i}) :
    Fintype.card (Over f g) = ∏ i, (Nat.card {a // f a = i}).factorial := by
  rw [Fintype.card_congr (overFibers f g), Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  simpa only [Nat.card_eq_fintype_card] using
    Fintype.card_equiv (Fintype.equivOfCardEq (by
      simpa only [Nat.card_eq_fintype_card] using h i))
end Counting

/-- Compose the row numbering and the column numbering; retain the row numbering
as the inverse data. -/
def composeNumberings {A B I J : Type*} (r : A → I) (c : B → J) (f : A → J) :
    (Over r r × Over f c) ≃
      ((σ : A ≃ B) × Over (fun a => (r a, c (σ a))) (fun a => (r a, f a))) where
  toFun p := ⟨p.1.val.trans p.2.val, ⟨p.1.val, fun a =>
    Prod.ext (p.1.property a) (p.2.property (p.1.val a)).symm⟩⟩
  invFun p := (⟨p.2.val, fun a => congrArg Prod.fst (p.2.property a)⟩,
    ⟨p.2.val.symm.trans p.1, fun a => by
      have h := congrArg Prod.snd (p.2.property (p.2.val.symm a))
      simpa using h.symm⟩)
  left_inv p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      apply Equiv.ext
      intro a
      simp
  right_inv p := by
    rcases p with ⟨σ, e, he⟩
    dsimp
    have h : e.trans (e.symm.trans σ) = σ := by ext a; simp
    apply Sigma.ext h
    apply (Subtype.heq_iff_coe_eq (by
      intro v
      dsimp
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply])).mpr
    rfl

variable {D : ℕ} {B : Margins D}
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable

def rowLabel (a : RowSlot B) : Fin B.I := a.1
def colLabel (a : ColSlot B) : Fin B.J := a.1
def jointLabel (σ : Matching B) (a : RowSlot B) : Fin B.I × Fin B.J :=
  (a.1, (σ a).1)

theorem card_row_fiber (i : Fin B.I) :
    Nat.card {a : RowSlot B // rowLabel a = i} = B.r i := by
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_subtype, Finset.card_filter]
  change (∑ a : (i : Fin B.I) × Fin (B.r i), if a.1 = i then 1 else 0) = _
  rw [Fintype.sum_sigma]
  have hs (k : Fin B.I) :
      (∑ _a : Fin (B.r k), if k = i then (1 : ℕ) else 0) =
        if k = i then B.r k else 0 := by
    by_cases hk : k = i <;> simp [hk]
  simp_rw [hs]
  simp

theorem card_col_fiber (j : Fin B.J) :
    Nat.card {a : ColSlot B // colLabel a = j} = B.c j := by
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_subtype, Finset.card_filter]
  change (∑ a : (j : Fin B.J) × Fin (B.c j), if a.1 = j then 1 else 0) = _
  rw [Fintype.sum_sigma]
  have hs (k : Fin B.J) :
      (∑ _a : Fin (B.c k), if k = j then (1 : ℕ) else 0) =
        if k = j then B.c k else 0 := by
    by_cases hk : k = j <;> simp [hk]
  simp_rw [hs]
  simp

theorem card_joint_fiber (σ : Matching B) (i : Fin B.I) (j : Fin B.J) :
    Nat.card {a // jointLabel σ a = (i,j)} = cell (X σ) i j := by
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_subtype, Finset.card_filter]
  change (∑ a : (i : Fin B.I) × Fin (B.r i), if (a.1, (σ a).1) = (i,j) then 1 else 0) = _
  rw [Fintype.sum_sigma]
  simp only [Prod.mk.injEq, ite_and]
  rw [cell_X]
  unfold slotTable
  rw [Finset.card_filter]
  have hs (k : Fin B.I) :
      (∑ a : Fin (B.r k), if k = i then (if (σ ⟨k,a⟩).1 = j then 1 else 0) else 0) =
      if k = i then (∑ a : Fin (B.r k), if (σ ⟨k,a⟩).1 = j then 1 else 0) else 0 := by
    split_ifs <;> simp_all only [Finset.sum_const_zero]
  simp_rw [hs]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem card_matching_col_fiber (σ : Matching B) (j : Fin B.J) :
    Nat.card {a : RowSlot B // colLabel (σ a) = j} = B.c j := by
  rw [Nat.card_congr ((overFibers (fun a => colLabel (σ a)) colLabel)
    ⟨σ, fun _ => rfl⟩ j), card_col_fiber]

theorem table_eq_of_numbering (σ τ : Matching B)
    (e : Over (jointLabel σ) (jointLabel τ)) : X σ = X τ := by
  apply Subtype.ext
  funext i j
  apply Fin.ext
  exact (card_joint_fiber σ i j).symm.trans
    ((Nat.card_congr (overFibers _ _ e (i,j))).trans (card_joint_fiber τ i j))

theorem card_numberings (σ : Matching B) (x : Ω B) :
    Fintype.card (Over (jointLabel σ) (jointLabel (matchingOfTable x))) =
      if X σ = x then ∏ i, ∏ j, (cell x i j).factorial else 0 := by
  by_cases hx : X σ = x
  · rw [if_pos hx, card_over]
    · rw [Fintype.prod_prod_type]
      simp_rw [card_joint_fiber, hx]
    · rintro ⟨i,j⟩
      simp only [card_joint_fiber, X_matchingOfTable, hx]
  · rw [if_neg hx]
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun e => hx ((table_eq_of_numbering σ (matchingOfTable x) e).trans
      (X_matchingOfTable x))⟩

/-- The natural-number factorial fiber formula, including zero-size margins.
The matching supplied by C1 identifies the numbered cell tickets with row slots.
`composeNumberings` counts all row/column numberings, while `card_numberings`
counts the remaining cell numberings above each matching. -/
theorem fiber_weight_nat (x : Ω B) :
    fiberCard x * (∏ i, ∏ j, (cell x i j).factorial) =
      (∏ i, (B.r i).factorial) * ∏ j, (B.c j).factorial := by
  have h := Fintype.card_congr
    (composeNumberings (@rowLabel D B) (@colLabel D B)
      (fun a => colLabel (matchingOfTable x a)))
  rw [Fintype.card_prod, Fintype.card_sigma] at h
  have hr : Fintype.card (Over (@rowLabel D B) rowLabel) =
      ∏ i, (B.r i).factorial := by
    rw [card_over _ _ (fun _ => rfl)]
    simp_rw [card_row_fiber]
  have hc : Fintype.card (Over (fun a => colLabel (matchingOfTable x a)) colLabel) =
      ∏ j, (B.c j).factorial := by
    rw [card_over _ _ (fun j => (card_matching_col_fiber _ j).trans (card_col_fiber j).symm)]
    simp_rw [card_matching_col_fiber]
  rw [hr, hc] at h
  change _ = ∑ σ : Matching B, Fintype.card
    (Over (jointLabel σ) (jointLabel (matchingOfTable x))) at h
  simp_rw [card_numberings] at h
  simpa only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, fiberCard] using h.symm

/-- Every fiber has the same factorial-weighted size. -/
theorem fiber_weight (B : Margins D) : FiberWeight B := by
  intro x
  have h := fiber_weight_nat x
  unfold W marginWeight
  exact_mod_cast h

theorem projected_ν_eq_uniform (B : Margins D) :
    pushforward X (ν B) = (π : Ω B → ℝ) :=
  projected_ν_eq_uniform_of_fiberWeight B (fiber_weight B)

theorem projected_ν_expectation_eq (B : Margins D) (g : Ω B → ℝ) :
    E (ν B) (fun σ => g (X σ)) = E π g := by
  rw [← projected_ν_expectation, projected_ν_eq_uniform]

theorem expectation_inv_weight (B : Margins D) :
    E (π : Ω B → ℝ) (fun x => (W x)⁻¹) = (Z B)⁻¹ := by
  rw [← projected_ν_expectation_eq B]
  unfold E
  have he (σ : Matching B) : ν B σ * (W (X σ))⁻¹ = u B σ * (Z B)⁻¹ := by
    unfold ν
    have hw := ne_of_gt (W_pos (X σ))
    simp only [div_eq_mul_inv]
    calc
      _ = u B σ * (Z B)⁻¹ * (W (X σ) * (W (X σ))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hw, mul_one]
  simp_rw [he]
  rw [← Finset.sum_mul, (u_prob B).2, one_mul]

/-- The upper bound follows from the nonnegative variance of W under u. -/
theorem Z_le_expectation_weight (B : Margins D) :
    Z B ≤ E (π : Ω B → ℝ) W := by
  have hz : Z B ≠ 0 := ne_of_gt (Z_pos B)
  have hsecond : Z B * E (ν B) (fun σ => W (X σ)) =
      ∑ σ : Matching B, u B σ * W (X σ) ^ 2 := by
    unfold E
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    unfold ν
    field_simp
    ring
  have hvar : 0 ≤ ∑ σ : Matching B, u B σ * (W (X σ) - Z B) ^ 2 :=
    Finset.sum_nonneg (fun σ _ => mul_nonneg ((u_prob B).1 σ) (sq_nonneg _))
  have hexpand : (∑ σ : Matching B, u B σ * (W (X σ) - Z B) ^ 2) =
      (∑ σ : Matching B, u B σ * W (X σ)^2) - (Z B)^2 := by
    calc
      _ = ∑ σ : Matching B, (u B σ * W (X σ)^2 -
          2 * Z B * (u B σ * W (X σ)) + u B σ * (Z B)^2) := by
            apply Finset.sum_congr rfl
            intro σ _
            ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, (u_prob B).2]
        change _ - 2 * Z B * Z B + 1 * (Z B)^2 = _
        ring
  rw [hexpand, ← hsecond, projected_ν_expectation_eq] at hvar
  nlinarith [Z_pos B]

theorem Z_bounds (B : Margins D) :
    1 ≤ Z B ∧ Z B ≤ E (π : Ω B → ℝ) W :=
  ⟨Z_one_le B, Z_le_expectation_weight B⟩

end DG.C2
