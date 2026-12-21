import DG.SlotContract

noncomputable section
open scoped BigOperators
namespace DG
variable {D : ℕ} {B : Margins D}

def rowCellEquiv (x : Ω B) (i : Fin B.I) :
    Fin (B.r i) ≃ ((j : Fin B.J) × Fin (cell x i j)) :=
  Fintype.equivOfCardEq (by
    simpa only [Fintype.card_fin, Fintype.card_sigma] using (x.property.1 i).symm)

def colCellEquiv (x : Ω B) (j : Fin B.J) :
    ((i : Fin B.I) × Fin (cell x i j)) ≃ Fin (B.c j) :=
  Fintype.equivOfCardEq (by
    simpa only [Fintype.card_fin, Fintype.card_sigma] using x.property.2 j)

def transposeCellSlots (x : Ω B) :
    ((i : Fin B.I) × (j : Fin B.J) × Fin (cell x i j)) ≃
      ((j : Fin B.J) × (i : Fin B.I) × Fin (cell x i j)) where
  toFun a := ⟨a.2.1, a.1, a.2.2⟩
  invFun a := ⟨a.2.1, a.1, a.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def matchingOfTable (x : Ω B) : Matching B :=
  (Equiv.sigmaCongrRight (rowCellEquiv x)).trans
    ((transposeCellSlots x).trans
      (Equiv.sigmaCongrRight (colCellEquiv x)))

theorem matchingOfTable_column (x : Ω B) (i : Fin B.I) (a : Fin (B.r i)) :
    (matchingOfTable x ⟨i,a⟩).1 = (rowCellEquiv x i a).1 := rfl

theorem slotTable_matchingOfTable (x : Ω B) (i : Fin B.I) (j : Fin B.J) :
    slotTable (matchingOfTable x) i j = cell x i j := by
  classical
  simp only [slotTable, Finset.card_filter, matchingOfTable_column]
  rw [Equiv.sum_comp (rowCellEquiv x i)
    (fun a : (k : Fin B.J) × Fin (cell x i k) => if a.1 = j then (1 : ℕ) else 0)]
  rw [Fintype.sum_sigma]
  have h (k : Fin B.J) :
      (∑ _a : Fin (cell x i k), if k = j then (1 : ℕ) else 0) =
        if k = j then cell x i k else 0 := by
    by_cases hk : k = j <;> simp [hk]
  simp_rw [h]
  simp

theorem X_matchingOfTable (x : Ω B) : X (matchingOfTable x) = x := by
  apply Subtype.ext
  funext i j
  apply Fin.ext
  exact slotTable_matchingOfTable x i j

theorem X_surjective (B : Margins D) : Function.Surjective (@X D B) :=
  fun x => ⟨matchingOfTable x, X_matchingOfTable x⟩
theorem card_matching (B : Margins D) :
    Fintype.card (Matching B) = B.N.factorial := by
  rw [Fintype.card_equiv (canonicalMatching B), card_rowSlot]

theorem card_omega_le_factorial (B : Margins D) :
    Fintype.card (Ω B) ≤ B.N.factorial := by
  rw [← card_matching B]
  exact Fintype.card_le_of_surjective X (X_surjective B)

end DG
