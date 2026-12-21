import DG.B3
import DG.PositiveCell

noncomputable section
open scoped BigOperators
namespace DG.O1
open DG
variable {D : ℕ} {B : Margins D}
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable

/-! ### Positive cells in one row or column -/

def rowPos (x : Ω B) (i : Fin B.I) : Finset (Fin B.I × Fin B.J) :=
  (Finset.univ.filter fun l => 0 < cell x i l).image fun l => (i, l)

def colPos (x : Ω B) (j : Fin B.J) : Finset (Fin B.I × Fin B.J) :=
  (Finset.univ.filter fun k => 0 < cell x k j).image fun k => (k, j)

theorem mem_rowPos {x : Ω B} {i : Fin B.I} {f : Fin B.I × Fin B.J} :
    f ∈ rowPos x i ↔ f.1 = i ∧ 0 < cell x f.1 f.2 := by
  obtain ⟨k, l⟩ := f
  simp only [rowPos, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.mk.injEq]
  constructor
  · rintro ⟨l', h, rfl, rfl⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨l, h, rfl, rfl⟩

theorem mem_colPos {x : Ω B} {j : Fin B.J} {f : Fin B.I × Fin B.J} :
    f ∈ colPos x j ↔ f.2 = j ∧ 0 < cell x f.1 f.2 := by
  obtain ⟨k, l⟩ := f
  simp only [colPos, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.mk.injEq]
  constructor
  · rintro ⟨k', h, rfl, rfl⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨k, h, rfl, rfl⟩

theorem rowPos_card_le (x : Ω B) (i : Fin B.I) : (rowPos x i).card ≤ D := by
  refine Finset.card_image_le.trans ?_
  calc (Finset.univ.filter fun l => 0 < cell x i l).card
        = ∑ l ∈ Finset.univ.filter (fun l => 0 < cell x i l), 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ l ∈ Finset.univ.filter (fun l => 0 < cell x i l), cell x i l :=
        Finset.sum_le_sum fun l hl => (Finset.mem_filter.mp hl).2
    _ ≤ ∑ l, cell x i l := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = B.r i := x.property.1 i
    _ ≤ D := B.r_le i

theorem colPos_card_le (x : Ω B) (j : Fin B.J) : (colPos x j).card ≤ D := by
  refine Finset.card_image_le.trans ?_
  calc (Finset.univ.filter fun k => 0 < cell x k j).card
        = ∑ k ∈ Finset.univ.filter (fun k => 0 < cell x k j), 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ k ∈ Finset.univ.filter (fun k => 0 < cell x k j), cell x k j :=
        Finset.sum_le_sum fun k hk => (Finset.mem_filter.mp hk).2
    _ ≤ ∑ k, cell x k j := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = B.c j := x.property.2 j
    _ ≤ D := B.c_le j

/-! ### Exchanges leaving one table -/

/-- Positive cells usable as partners of `e`: outside its row and column. -/
def partners (x : Ω B) (e : Fin B.I × Fin B.J) : Finset (Fin B.I × Fin B.J) :=
  (B2.posCells x).filter fun f => f.1 ≠ e.1 ∧ f.2 ≠ e.2

theorem posCells_card_le_partners (x : Ω B) (e : Fin B.I × Fin B.J) :
    (B2.posCells x).card ≤ (partners x e).card + 2 * D := by
  have hsub : B2.posCells x ⊆ partners x e ∪ (rowPos x e.1 ∪ colPos x e.2) := by
    intro f hf
    have hp := B2.mem_posCells.mp hf
    by_cases h1 : f.1 = e.1
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (mem_rowPos.mpr ⟨h1, hp⟩))
    by_cases h2 : f.2 = e.2
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (mem_colPos.mpr ⟨h2, hp⟩))
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf, h1, h2⟩)
  have h3 := Finset.card_le_card hsub
  have h4 := Finset.card_union_le (partners x e) (rowPos x e.1 ∪ colPos x e.2)
  have h5 := Finset.card_union_le (rowPos x e.1) (colPos x e.2)
  have h6 := rowPos_card_le x e.1
  have h7 := colPos_card_le x e.2
  omega

theorem partners_card_le (x : Ω B) (e : Fin B.I × Fin B.J) (he : 0 < cell x e.1 e.2) :
    (partners x e).card ≤ (B3.decreasingNeighbors x e).card := by
  have hex : ∀ f ∈ partners x e, ∃ y, y ∈ B3.decreasingNeighbors x e ∧
      B3.decreasing x y = {e, f} := by
    intro f hf
    obtain ⟨hp, h1, h2⟩ := Finset.mem_filter.mp hf
    obtain ⟨y, ha, hd⟩ := B3.exists_adj_of_positive_pair x e f (Ne.symm h1) (Ne.symm h2) he
      (B2.mem_posCells.mp hp)
    refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, ?_⟩, hd⟩
    rw [hd]; simp
  haveI : Nonempty (Ω B) := omega_nonempty B
  choose! g hg using hex
  apply Finset.card_le_card_of_injOn g
  · intro f hf; exact (hg f hf).1
  · intro f hf f' hf' h
    have h1 := (hg f hf).2
    have h2 := (hg f' hf').2
    rw [h] at h1
    have hpair : ({e, f} : Finset (Fin B.I × Fin B.J)) = {e, f'} := h1.symm.trans h2
    have hfe : f ≠ e := fun h => (Finset.mem_filter.mp hf).2.1 (by rw [h])
    have hmem : f ∈ ({e, f'} : Finset (Fin B.I × Fin B.J)) := hpair ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact absurd h hfe
    · exact h

/-- Each table where `e` is positive has at least `N/D - 2D` exchanges decreasing `e`. -/
theorem local_bound (x : Ω B) (e : Fin B.I × Fin B.J) (he : 0 < cell x e.1 e.2) :
    B.N ≤ D * (B3.decreasingNeighbors x e).card + 2 * D ^ 2 := by
  have h1 := B2.N_le_D_mul_posCells_card x
  have h2 := posCells_card_le_partners x e
  have h3 := partners_card_le x e he
  calc B.N ≤ D * (B2.posCells x).card := h1
    _ ≤ D * ((B3.decreasingNeighbors x e).card + 2 * D) :=
        Nat.mul_le_mul_left _ (h2.trans (by omega))
    _ = _ := by ring

/-! ### Exchanges arriving at one table -/

theorem reverse_pair {x y : Ω B} (hxy : Adj x y) {e : Fin B.I × Fin B.J}
    (he : e ∈ B3.decreasing x y) :
    ∃ g h, g ∈ rowPos y e.1 ∧ h ∈ colPos y e.2 ∧ B3.decreasing y x = {g, h} := by
  obtain ⟨a, s, hs⟩ := hxy
  have hs' := B1.step_symm hs
  have hd : B3.decreasing x y = B1.decSet a s := B1.step_decreasing hs
  have hd' : B3.decreasing y x = B1.decSet a (!s) := B1.step_decreasing hs'
  have hpos : ∀ f ∈ B1.decSet a (!s), 0 < cell y f.1 f.2 :=
    fun f hf => B1.decSet_pos hs'.1 hf
  rw [hd] at he
  rw [hd']
  cases s
  · simp only [B1.decSet, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
      Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact ⟨(a.i, a.j'), (a.i', a.j),
        mem_rowPos.mpr ⟨rfl, hpos _ (by simp [B1.decSet])⟩,
        mem_colPos.mpr ⟨rfl, hpos _ (by simp [B1.decSet])⟩, by simp [B1.decSet]⟩
    · exact ⟨(a.i', a.j), (a.i, a.j'),
        mem_rowPos.mpr ⟨rfl, hpos _ (by simp [B1.decSet])⟩,
        mem_colPos.mpr ⟨rfl, hpos _ (by simp [B1.decSet])⟩,
        by simp [B1.decSet, Finset.pair_comm]⟩
  · simp only [B1.decSet, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact ⟨(a.i, a.j), (a.i', a.j'),
        mem_rowPos.mpr ⟨rfl, hpos _ (by simp [B1.decSet])⟩,
        mem_colPos.mpr ⟨rfl, hpos _ (by simp [B1.decSet])⟩, by simp [B1.decSet]⟩
    · exact ⟨(a.i', a.j'), (a.i, a.j),
        mem_rowPos.mpr ⟨rfl, hpos _ (by simp [B1.decSet])⟩,
        mem_colPos.mpr ⟨rfl, hpos _ (by simp [B1.decSet])⟩,
        by simp [B1.decSet, Finset.pair_comm]⟩

/-- Tables from which one exchange decreasing `e` leads to `y`. -/
def reverseSet (y : Ω B) (e : Fin B.I × Fin B.J) : Finset (Ω B) :=
  Finset.univ.filter fun x => Adj x y ∧ e ∈ B3.decreasing x y

theorem reverseSet_card_le (y : Ω B) (e : Fin B.I × Fin B.J) :
    (reverseSet y e).card ≤ D ^ 2 := by
  calc (reverseSet y e).card
        ≤ ((rowPos y e.1 ×ˢ colPos y e.2).image
            fun p => ({p.1, p.2} : Finset (Fin B.I × Fin B.J))).card := by
        apply Finset.card_le_card_of_injOn (fun x => B3.decreasing y x)
        · intro x hx
          obtain ⟨ha, he⟩ := (Finset.mem_filter.mp hx).2
          obtain ⟨g, h, hg, hh, hd⟩ := reverse_pair ha he
          exact Finset.mem_image.mpr ⟨(g, h), Finset.mem_product.mpr ⟨hg, hh⟩, hd.symm⟩
        · intro x hx x' hx' h
          exact B3.eq_of_decreasing_eq (B1.adj_symm (Finset.mem_filter.mp hx).2.1)
            (B1.adj_symm (Finset.mem_filter.mp hx').2.1) h
    _ ≤ (rowPos y e.1 ×ˢ colPos y e.2).card := Finset.card_image_le
    _ = (rowPos y e.1).card * (colPos y e.2).card := Finset.card_product _ _
    _ ≤ D * D := Nat.mul_le_mul (rowPos_card_le _ _) (colPos_card_le _ _)
    _ = D ^ 2 := (sq D).symm

theorem sum_neighbors_eq (e : Fin B.I × Fin B.J) :
    ∑ x : Ω B, (B3.decreasingNeighbors x e).card = ∑ y : Ω B, (reverseSet y e).card := by
  simp only [B3.decreasingNeighbors, reverseSet, Finset.card_filter]
  rw [Finset.sum_comm]

/-! ### Double counting -/

/-- Tables in which cell `e` is positive. -/
def posEvent (B : Margins D) (e : Fin B.I × Fin B.J) : Finset (Ω B) :=
  Finset.univ.filter fun x => 0 < cell x e.1 e.2

theorem card_mul_le (e : Fin B.I × Fin B.J) :
    (posEvent B e).card * B.N ≤
      D ^ 3 * Fintype.card (Ω B) + 2 * D ^ 2 * (posEvent B e).card := by
  set nb : Ω B → ℕ := fun x => (B3.decreasingNeighbors x e).card
  have h1 : (posEvent B e).card * B.N ≤
      ∑ x ∈ posEvent B e, (D * nb x + 2 * D ^ 2) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x hx => local_bound x e (Finset.mem_filter.mp hx).2
  have h2 : ∑ x ∈ posEvent B e, (D * nb x + 2 * D ^ 2) =
      D * ∑ x ∈ posEvent B e, nb x + 2 * D ^ 2 * (posEvent B e).card := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
      mul_comm ((posEvent B e).card)]
  have h3 : ∑ x ∈ posEvent B e, nb x ≤ ∑ x, nb x :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h4 : ∑ x, nb x = ∑ y : Ω B, (reverseSet y e).card := sum_neighbors_eq e
  have h5 : ∑ y : Ω B, (reverseSet y e).card ≤ ∑ _y : Ω B, D ^ 2 :=
    Finset.sum_le_sum fun y _ => reverseSet_card_le y e
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h5
  have h6 : D * ∑ x ∈ posEvent B e, nb x ≤ D * (Fintype.card (Ω B) * D ^ 2) :=
    Nat.mul_le_mul_left _ (h3.trans (h4 ▸ h5))
  have h7 : D * (Fintype.card (Ω B) * D ^ 2) = D ^ 3 * Fintype.card (Ω B) := by ring
  omega

theorem card_omega_pos (B : Margins D) : 0 < Fintype.card (Ω B) := by
  letI : Nonempty (Ω B) := omega_nonempty B
  exact Fintype.card_pos

theorem positiveCellMass_eq (e : Fin B.I × Fin B.J) :
    positiveCellMass B e.1 e.2 = ((posEvent B e).card : ℝ) / Fintype.card (Ω B) := by
  unfold positiveCellMass posEvent π
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv]

/-- `π(A_e) (N/D - 2D) ≤ D²`. -/
theorem mass_mul_le (hD : 0 < D) (e : Fin B.I × Fin B.J) :
    positiveCellMass B e.1 e.2 * (n B / D - 2 * D) ≤ (D : ℝ) ^ 2 := by
  have key : ((posEvent B e).card : ℝ) * B.N ≤
      (D : ℝ) ^ 3 * Fintype.card (Ω B) + 2 * (D : ℝ) ^ 2 * (posEvent B e).card := by
    exact_mod_cast card_mul_le e
  have hw : (0 : ℝ) < Fintype.card (Ω B) := by exact_mod_cast card_omega_pos B
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  rw [positiveCellMass_eq, B2.n_eq]
  have hrw : ((posEvent B e).card : ℝ) / Fintype.card (Ω B) * ((B.N : ℝ) / D - 2 * D) =
      (((posEvent B e).card : ℝ) * B.N - 2 * (D : ℝ) ^ 2 * (posEvent B e).card) /
        (Fintype.card (Ω B) * D) := by
    field_simp; ring
  rw [hrw, div_le_iff₀ (by positivity)]
  nlinarith

/-- `π(A_e) ≤ 2D³/N` once `N ≥ 4D²`. -/
theorem mass_le (hD : 0 < D) (h4 : 4 * D ^ 2 ≤ B.N) (e : Fin B.I × Fin B.J) :
    positiveCellMass B e.1 e.2 ≤ 2 * (D : ℝ) ^ 3 / n B := by
  have key : ((posEvent B e).card : ℝ) * B.N ≤
      (D : ℝ) ^ 3 * Fintype.card (Ω B) + 2 * (D : ℝ) ^ 2 * (posEvent B e).card := by
    exact_mod_cast card_mul_le e
  have h4r : 4 * (D : ℝ) ^ 2 ≤ B.N := by exact_mod_cast h4
  have hw : (0 : ℝ) < Fintype.card (Ω B) := by exact_mod_cast card_omega_pos B
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hN : (0 : ℝ) < B.N := lt_of_lt_of_le (by positivity) h4r
  have ha : (0 : ℝ) ≤ (posEvent B e).card := Nat.cast_nonneg _
  rw [positiveCellMass_eq, B2.n_eq, div_le_div_iff₀ hw hN]
  nlinarith [mul_le_mul_of_nonneg_right h4r ha]

theorem mass_pos (e : Fin B.I × Fin B.J) : 0 < positiveCellMass B e.1 e.2 :=
  positiveCellMass_pos B e.1 e.2

theorem mass_lt_one (hD : 0 < D) (h4 : 4 * D ^ 2 ≤ B.N) (h2 : 2 * D ^ 3 < B.N)
    (e : Fin B.I × Fin B.J) : positiveCellMass B e.1 e.2 < 1 := by
  have h2r : 2 * (D : ℝ) ^ 3 < B.N := by exact_mod_cast h2
  have hN : (0 : ℝ) < n B := by rw [B2.n_eq]; linarith [pow_nonneg (Nat.cast_nonneg D : (0:ℝ) ≤ D) 3]
  calc positiveCellMass B e.1 e.2 ≤ 2 * (D : ℝ) ^ 3 / n B := mass_le hD h4 e
    _ < 1 := by rw [div_lt_one hN, B2.n_eq]; exact h2r

/-- Summing the cell bound over at most `N` cells. -/
theorem sum_mass_le (hD : 0 < D) (h4 : 4 * D ^ 2 ≤ B.N) (S : Finset (Fin B.I × Fin B.J))
    (hS : S.card ≤ B.N) : ∑ e ∈ S, positiveCellMass B e.1 e.2 ≤ 2 * (D : ℝ) ^ 3 := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have h4r : 4 * (D : ℝ) ^ 2 ≤ B.N := by exact_mod_cast h4
  have hN : (0 : ℝ) < n B := by rw [B2.n_eq]; exact lt_of_lt_of_le (by positivity) h4r
  calc ∑ e ∈ S, positiveCellMass B e.1 e.2 ≤ ∑ _e ∈ S, 2 * (D : ℝ) ^ 3 / n B :=
        Finset.sum_le_sum fun e _ => mass_le hD h4 e
    _ = S.card * (2 * (D : ℝ) ^ 3 / n B) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ n B * (2 * (D : ℝ) ^ 3 / n B) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [B2.n_eq]; exact_mod_cast hS
    _ = 2 * (D : ℝ) ^ 3 := by field_simp

/-! ### Nontriviality -/

theorem exists_zero_cell (hD : 0 < D) (h4 : 4 * D ^ 2 ≤ B.N) (h2 : 2 * D ^ 3 < B.N)
    (e : Fin B.I × Fin B.J) : ∃ y : Ω B, cell y e.1 e.2 = 0 := by
  by_contra hc
  push_neg at hc
  have hall : posEvent B e = Finset.univ := by
    ext y
    simp [posEvent, Nat.pos_iff_ne_zero, hc y]
  have hw : (0 : ℝ) < Fintype.card (Ω B) := by exact_mod_cast card_omega_pos B
  have hm := mass_lt_one hD h4 h2 e
  rw [positiveCellMass_eq, hall, Finset.card_univ, div_self (ne_of_gt hw)] at hm
  exact lt_irrefl _ hm

theorem cells_nonempty (hN : 0 < B.N) : Nonempty (Fin B.I × Fin B.J) := by
  have hI := B2.N_le_D_mul_I B
  have hJ := B2.N_le_D_mul_J B
  have hI' : 0 < B.I := by
    rcases Nat.eq_zero_or_pos B.I with h | h
    · rw [h, mul_zero] at hI; omega
    · exact h
  have hJ' : 0 < B.J := by
    rcases Nat.eq_zero_or_pos B.J with h | h
    · rw [h, mul_zero] at hJ; omega
    · exact h
  exact ⟨(⟨0, hI'⟩, ⟨0, hJ'⟩)⟩

theorem nontrivial (hD : 0 < D) (h4 : 4 * D ^ 2 ≤ B.N) (h2 : 2 * D ^ 3 < B.N) :
    Nontrivial (Ω B) := by
  obtain ⟨e⟩ := cells_nonempty (B := B) (by omega)
  obtain ⟨x, hx⟩ := exists_positive_cell B e.1 e.2
  obtain ⟨y, hy⟩ := exists_zero_cell hD h4 h2 e
  exact ⟨x, y, fun h => by subst h; omega⟩

/-! ### Indicator, variance and exit flow -/

section General
variable {α : Type*} [Fintype α]

def indicator (A : α → Prop) : α → ℝ := fun x => if A x then 1 else 0

/-- Stationary flow from `A` to its complement. -/
def exitFlow (H : Kernel α) (A : α → Prop) : ℝ :=
  ∑ x, ∑ y, if A x ∧ ¬ A y then π x * H x y else 0

theorem π_nonneg (x : α) : 0 ≤ (π x : ℝ) := by
  unfold π; positivity

theorem E_indicator (A : α → Prop) :
    E π (indicator A) = ∑ x, if A x then π x else 0 := by
  unfold E indicator
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

theorem var_indicator (A : α → Prop) :
    Var π (indicator A) = E π (indicator A) * (1 - E π (indicator A)) := by
  have hsq : (fun x => indicator A x ^ 2) = indicator A := by
    funext x; unfold indicator; split_ifs <;> norm_num
  unfold Var
  rw [hsq]
  ring

theorem dir_indicator (H : Kernel α) (hS : ∀ x y, H x y = H y x) (A : α → Prop) :
    Dir H (indicator A) = exitFlow H A := by
  unfold Dir exitFlow
  have hterm : ∀ x y, π x * H x y * (indicator A x - indicator A y) ^ 2 =
      (if A x ∧ ¬ A y then π x * H x y else 0) +
        (if A y ∧ ¬ A x then π y * H y x else 0) := by
    intro x y
    have hp : (π y : ℝ) = π x := rfl
    unfold indicator
    by_cases hx : A x <;> by_cases hy : A y <;> simp [hx, hy, hp, hS x y]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hswap : (∑ x, ∑ y, if A y ∧ ¬ A x then (π y : ℝ) * H y x else 0) =
      ∑ x, ∑ y, if A x ∧ ¬ A y then (π x : ℝ) * H x y else 0 := Finset.sum_comm
  rw [hswap]
  ring

theorem dir_sub_const (H : Kernel α) (h : α → ℝ) (c : ℝ) :
    Dir H (fun x => h x - c) = Dir H h := by
  unfold Dir
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end General

/-- Indicator of the event that cell `e` is positive. -/
def ind (B : Margins D) (e : Fin B.I × Fin B.J) : Ω B → ℝ :=
  indicator fun x : Ω B => 0 < cell x e.1 e.2

theorem E_ind (e : Fin B.I × Fin B.J) : E π (ind B e) = positiveCellMass B e.1 e.2 := by
  rw [ind, E_indicator]
  unfold positiveCellMass
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> rfl

theorem var_ind (e : Fin B.I × Fin B.J) :
    Var π (ind B e) = positiveCellMass B e.1 e.2 * (1 - positiveCellMass B e.1 e.2) := by
  rw [ind, var_indicator, ← ind, E_ind]

theorem var_ind_pos (hD : 0 < D) (h4 : 4 * D ^ 2 ≤ B.N) (h2 : 2 * D ^ 3 < B.N)
    (e : Fin B.I × Fin B.J) : 0 < Var π (ind B e) := by
  rw [var_ind]
  exact mul_pos (mass_pos e) (sub_pos.mpr (mass_lt_one hD h4 h2 e))

theorem KF_nonneg_of_ne {x y : Ω B} (h : x ≠ y) {F : ℝ} (hF : 0 < F) :
    0 ≤ KF B F x y := by
  unfold KF
  rw [if_neg h]
  split_ifs
  · positivity
  · exact le_refl 0

/-- The flow out of `A_e` is at most `π(A_e) q`. -/
theorem exitFlow_le (e : Fin B.I × Fin B.J) {F : ℝ} (hF : 0 < F) :
    exitFlow (KF B F) (fun x : Ω B => 0 < cell x e.1 e.2) ≤
      positiveCellMass B e.1 e.2 * q B F := by
  unfold exitFlow positiveCellMass
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : 0 < cell x e.1 e.2
  · simp only [hx, true_and, if_true]
    calc (∑ y, if ¬ 0 < cell y e.1 e.2 then π x * KF B F x y else 0)
          = π x * ∑ y, (if ¬ 0 < cell y e.1 e.2 then KF B F x y else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> simp
      _ ≤ π x * ∑ y, (if cell y e.1 e.2 < cell x e.1 e.2 then KF B F x y else 0) := by
          apply mul_le_mul_of_nonneg_left _ (π_nonneg x)
          apply Finset.sum_le_sum
          intro y _
          by_cases hy : 0 < cell y e.1 e.2
          · rw [if_neg (not_not.mpr hy)]
            split_ifs with hlt
            · exact KF_nonneg_of_ne (by rintro rfl; exact lt_irrefl _ hlt) hF
            · exact le_refl 0
          · have hlt : cell y e.1 e.2 < cell x e.1 e.2 := by omega
            rw [if_pos hy, if_pos hlt]
      _ ≤ π x * q B F :=
          mul_le_mul_of_nonneg_left (B3.single_decrease_probability x e hF) (π_nonneg x)
  · simp [hx]

theorem dir_ind_eq (e : Fin B.I × Fin B.J) (F : ℝ) :
    Dir (KF B F) (ind B e) = exitFlow (KF B F) (fun x : Ω B => 0 < cell x e.1 e.2) :=
  dir_indicator _ (B3.KF_symm F) _

/-- `Dir(1_{A_e}) ≤ π(A_e) q`. -/
theorem dir_ind_le (e : Fin B.I × Fin B.J) {F : ℝ} (hF : 0 < F) :
    Dir (KF B F) (ind B e) ≤ positiveCellMass B e.1 e.2 * q B F := by
  rw [dir_ind_eq]; exact exitFlow_le e hF

/-- The centred indicator has mean zero and the same Dirichlet form. -/
theorem E_ind_centred (e : Fin B.I × Fin B.J) :
    E π (fun x => ind B e x - positiveCellMass B e.1 e.2) = 0 := by
  have hs : ∑ x : Ω B, (π x : ℝ) = 1 := by
    simp only [π, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast (card_omega_pos B).ne')
  have h := E_ind (B := B) e
  unfold E at h ⊢
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul, h, sub_self]

end DG.O1
