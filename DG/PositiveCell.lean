import DG.SlotSurjection
import DG.Pushforward

noncomputable section
open scoped BigOperators
namespace DG
variable {D : ℕ} {B : Margins D}
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable

/-- Force the image of one row slot without disturbing bijectivity. -/
def matchingThrough (B : Margins D) (a : RowSlot B) (b : ColSlot B) : Matching B :=
  (canonicalMatching B).trans (Equiv.swap (canonicalMatching B a) b)

@[simp] theorem matchingThrough_apply (B : Margins D) (a : RowSlot B) (b : ColSlot B) :
    matchingThrough B a b a = b := by
  simp [matchingThrough, Equiv.trans_apply]

def matchingPositiveAt (B : Margins D) (i : Fin B.I) (j : Fin B.J) : Matching B :=
  matchingThrough B ⟨i, ⟨0, B.r_pos i⟩⟩ ⟨j, ⟨0, B.c_pos j⟩⟩

theorem slotTable_matchingPositiveAt (B : Margins D) (i : Fin B.I) (j : Fin B.J) :
    0 < slotTable (matchingPositiveAt B i j) i j := by
  unfold slotTable
  apply Finset.card_pos.mpr
  refine ⟨⟨0, B.r_pos i⟩, ?_⟩
  apply Finset.mem_filter.mpr
  constructor
  · exact Finset.mem_univ _
  · change (matchingThrough B ⟨i, ⟨0, B.r_pos i⟩⟩
      ⟨j, ⟨0, B.c_pos j⟩⟩ ⟨i, ⟨0, B.r_pos i⟩⟩).1 = j
    rw [matchingThrough_apply]

theorem exists_positive_cell (B : Margins D) (i : Fin B.I) (j : Fin B.J) :
    ∃ x : Ω B, 0 < cell x i j :=
  ⟨X (matchingPositiveAt B i j), slotTable_matchingPositiveAt B i j⟩

theorem fiberCard_pos (B : Margins D) (x : Ω B) : 0 < fiberCard x := by
  apply Finset.card_pos.mpr
  exact ⟨matchingOfTable x, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, X_matchingOfTable x⟩⟩

theorem projected_ν_pos (B : Margins D) (x : Ω B) :
    0 < pushforward X (ν B) x := by
  rw [projected_ν_mass]
  have hf : (0 : ℝ) < fiberCard x := by exact_mod_cast fiberCard_pos B x
  have hm : (0 : ℝ) < Fintype.card (Matching B) := by
    letI : Nonempty (Matching B) := ⟨canonicalMatching B⟩
    exact_mod_cast Fintype.card_pos
  exact mul_pos hf (div_pos (mul_pos (inv_pos.mpr hm) (W_pos x)) (Z_pos B))

/-- The stationary probability of a positive designated cell. -/
def positiveCellMass (B : Margins D) (i : Fin B.I) (j : Fin B.J) : ℝ :=
  ∑ x : Ω B, if 0 < cell x i j then π x else 0

theorem positiveCellMass_pos (B : Margins D) (i : Fin B.I) (j : Fin B.J) :
    0 < positiveCellMass B i j := by
  letI : Nonempty (Ω B) := omega_nonempty B
  have hc : (0 : ℝ) < Fintype.card (Ω B) := by exact_mod_cast Fintype.card_pos
  obtain ⟨x, hx⟩ := exists_positive_cell B i j
  apply Finset.sum_pos'
  · intro y _
    split_ifs
    · exact le_of_lt (inv_pos.mpr hc)
    · exact le_refl 0
  · exact ⟨x, Finset.mem_univ _, by simpa [hx, π] using inv_pos.mpr hc⟩
end DG
