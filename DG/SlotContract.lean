import DG.Core
import Mathlib.Data.Fintype.Perm

noncomputable section
open scoped BigOperators
namespace DG
variable {D : ℕ} {B : Margins D}

theorem slotTable_row (σ : Matching B) (i : Fin B.I) :
    ∑ j, slotTable σ i j = B.r i := by
  simp only [slotTable, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

theorem slotTable_col (σ : Matching B) (j : Fin B.J) :
    ∑ i, slotTable σ i j = B.c j := by
  classical
  simp only [slotTable, Finset.card_filter]
  rw [← Fintype.sum_sigma (fun a : RowSlot B => if (σ a).1 = j then (1 : ℕ) else 0)]
  rw [Equiv.sum_comp σ (fun b : ColSlot B => if b.1 = j then 1 else 0)]
  rw [Fintype.sum_sigma]
  have h (k : Fin B.J) :
      (∑ _a : Fin (B.c k), if k = j then (1 : ℕ) else 0) =
        if k = j then B.c k else 0 := by
    by_cases hk : k = j <;> simp [hk]
  simp_rw [h]
  simp

theorem slotTable_valid (σ : Matching B) : Valid B (slotTable σ) :=
  ⟨slotTable_row σ, slotTable_col σ⟩

def X (σ : Matching B) : Ω B :=
  (naturalEquiv B).symm ⟨slotTable σ, slotTable_valid σ⟩

@[simp] theorem cell_X (σ : Matching B) (i : Fin B.I) (j : Fin B.J) :
    cell (X σ) i j = slotTable σ i j := rfl

def u (B : Margins D) : Matching B → ℝ := π
def Z (B : Margins D) : ℝ := E (u B) (fun σ => W (X σ))
def ν (B : Margins D) (σ : Matching B) : ℝ := u B σ * W (X σ) / Z B

theorem card_rowSlot (B : Margins D) : Fintype.card (RowSlot B) = B.N := by
  simpa only [RowSlot, Fintype.card_sigma, Fintype.card_fin] using B.r_sum

theorem card_colSlot (B : Margins D) : Fintype.card (ColSlot B) = B.N := by
  simpa only [ColSlot, Fintype.card_sigma, Fintype.card_fin] using B.c_sum

def canonicalMatching (B : Margins D) : Matching B :=
  Fintype.equivOfCardEq ((card_rowSlot B).trans (card_colSlot B).symm)

theorem omega_nonempty (B : Margins D) : Nonempty (Ω B) :=
  ⟨X (canonicalMatching B)⟩

end DG
