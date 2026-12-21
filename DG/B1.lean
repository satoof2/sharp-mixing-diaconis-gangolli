import DG.Core
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

noncomputable section
open scoped BigOperators

namespace DG.B1
open DG

variable {D : ℕ} {B : Margins D}

theorem rect_ext {a b : Rectangle B} (hi : a.i = b.i) (hi' : a.i' = b.i')
    (hj : a.j = b.j) (hj' : a.j' = b.j') : a = b := by
  cases a; cases b
  dsimp only at hi hi' hj hj'
  subst hi hi' hj hj'
  rfl

def sgn (s : Bool) : ℤ := if s then 1 else -1

theorem delta_not (a : Rectangle B) (s : Bool) (i : Fin B.I) (j : Fin B.J) :
    delta a (!s) i j = - delta a s i j := by
  cases s <;> simp [delta]

theorem delta_ij (a : Rectangle B) (s : Bool) : delta a s a.i a.j = sgn s := by
  simp [delta, sgn, a.hi.ne, a.hj.ne]

theorem delta_i'j' (a : Rectangle B) (s : Bool) : delta a s a.i' a.j' = sgn s := by
  simp [delta, sgn, a.hi.ne', a.hj.ne']

theorem delta_ij' (a : Rectangle B) (s : Bool) : delta a s a.i a.j' = - sgn s := by
  simp [delta, sgn, a.hi.ne, a.hj.ne']

theorem delta_i'j (a : Rectangle B) (s : Bool) : delta a s a.i' a.j = - sgn s := by
  simp [delta, sgn, a.hi.ne', a.hj.ne]

theorem delta_eq_zero (a : Rectangle B) (s : Bool) (i : Fin B.I) (j : Fin B.J)
    (h : ¬((i = a.i ∨ i = a.i') ∧ (j = a.j ∨ j = a.j'))) : delta a s i j = 0 := by
  have h1 : ¬(i = a.i ∧ j = a.j ∨ i = a.i' ∧ j = a.j') := by tauto
  have h2 : ¬(i = a.i ∧ j = a.j' ∨ i = a.i' ∧ j = a.j) := by tauto
  unfold delta
  rw [if_neg h1, if_neg h2]
  simp

theorem sgn_ne_zero (s : Bool) : sgn s ≠ 0 := by cases s <;> simp [sgn]

theorem delta_ne_zero_iff (a : Rectangle B) (s : Bool) (i : Fin B.I) (j : Fin B.J) :
    delta a s i j ≠ 0 ↔ (i = a.i ∨ i = a.i') ∧ (j = a.j ∨ j = a.j') := by
  constructor
  · intro h
    by_contra h'
    exact h (delta_eq_zero a s i j h')
  · rintro ⟨hi | hi, hj | hj⟩ <;> subst hi hj
    · rw [delta_ij]; exact sgn_ne_zero s
    · rw [delta_ij']; exact neg_ne_zero.mpr (sgn_ne_zero s)
    · rw [delta_i'j]; exact neg_ne_zero.mpr (sgn_ne_zero s)
    · rw [delta_i'j']; exact sgn_ne_zero s

private theorem pair_eq {β : Type*} [LinearOrder β] {p p' q q' : β}
    (hp : p < p') (hq : q < q') (h1 : p = q ∨ p = q') (h2 : p' = q ∨ p' = q')
    (h3 : q = p ∨ q = p') : p = q ∧ p' = q' := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    subst_vars <;>
    first
    | exact ⟨rfl, rfl⟩
    | exact absurd hp (lt_irrefl _)
    | exact absurd hq (lt_irrefl _)
    | exact absurd (hp.trans hq) (lt_irrefl _)

/-- Rectangle and sign are determined by the displacement. -/
theorem eq_of_delta_eq {a b : Rectangle B} {s t : Bool}
    (h : ∀ i j, delta a s i j = delta b t i j) : a = b ∧ s = t := by
  have mem : ∀ (a b : Rectangle B) (s t : Bool), (∀ i j, delta a s i j = delta b t i j) →
      ∀ i j, (i = a.i ∨ i = a.i') → (j = a.j ∨ j = a.j') →
        (i = b.i ∨ i = b.i') ∧ (j = b.j ∨ j = b.j') := by
    intro a b s t h i j hi hj
    rw [← delta_ne_zero_iff b t, ← h]
    exact (delta_ne_zero_iff a s i j).2 ⟨hi, hj⟩
  have h' : ∀ i j, delta b t i j = delta a s i j := fun i j => (h i j).symm
  have A1 := mem a b s t h a.i a.j (Or.inl rfl) (Or.inl rfl)
  have A2 := mem a b s t h a.i' a.j' (Or.inr rfl) (Or.inr rfl)
  have B1 := mem b a t s h' b.i b.j (Or.inl rfl) (Or.inl rfl)
  obtain ⟨ei, ei'⟩ := pair_eq a.hi b.hi A1.1 A2.1 B1.1
  obtain ⟨ej, ej'⟩ := pair_eq a.hj b.hj A1.2 A2.2 B1.2
  have hab : a = b := rect_ext ei ei' ej ej'
  subst hab
  refine ⟨rfl, ?_⟩
  have := h a.i a.j
  rw [delta_ij, delta_ij] at this
  cases s <;> cases t <;> simp_all [sgn]

/-- Cells decreased by the move `(a, s)`. -/
def decSet (a : Rectangle B) (s : Bool) : Finset (Fin B.I × Fin B.J) :=
  if s then {(a.i, a.j'), (a.i', a.j)} else {(a.i, a.j), (a.i', a.j')}

theorem delta_neg_iff (a : Rectangle B) (s : Bool) (e : Fin B.I × Fin B.J) :
    delta a s e.1 e.2 < 0 ↔ e ∈ decSet a s := by
  obtain ⟨i, j⟩ := e
  by_cases hs : (i = a.i ∨ i = a.i') ∧ (j = a.j ∨ j = a.j')
  · obtain ⟨hi | hi, hj | hj⟩ := hs <;> subst hi hj <;>
      cases s <;>
      simp [decSet, delta_ij, delta_ij', delta_i'j, delta_i'j', sgn,
        a.hi.ne, a.hi.ne', a.hj.ne, a.hj.ne']
  · rw [delta_eq_zero a s i j hs]
    simp only [lt_irrefl, false_iff]
    intro hm
    apply hs
    cases s <;> simp [decSet] at hm <;> rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

theorem delta_eq_neg_one_iff (a : Rectangle B) (s : Bool) (e : Fin B.I × Fin B.J) :
    delta a s e.1 e.2 = -1 ↔ e ∈ decSet a s := by
  rw [← delta_neg_iff]
  obtain ⟨i, j⟩ := e
  by_cases hs : (i = a.i ∨ i = a.i') ∧ (j = a.j ∨ j = a.j')
  · obtain ⟨hi | hi, hj | hj⟩ := hs <;> subst hi hj <;> cases s <;>
      simp [delta_ij, delta_ij', delta_i'j, delta_i'j', sgn]
  · rw [delta_eq_zero a s i j hs]; norm_num

theorem filter_delta_neg (a : Rectangle B) (s : Bool) :
    (Finset.univ.filter fun e : Fin B.I × Fin B.J => delta a s e.1 e.2 < 0) = decSet a s := by
  ext e
  simp [delta_neg_iff]

theorem card_decSet (a : Rectangle B) (s : Bool) : (decSet a s).card = 2 := by
  cases s <;> simp [decSet, Finset.card_pair, Prod.ext_iff, a.hi.ne]

/-- The decreased cells determine rectangle and sign. -/
theorem eq_of_decSet_eq {a b : Rectangle B} {s t : Bool}
    (h : decSet a s = decSet b t) : a = b ∧ s = t := by
  have ha := a.hi; have ha' := a.hj; have hb := b.hi; have hb' := b.hj
  have m1 : ∀ e, e ∈ decSet a s → e ∈ decSet b t := fun e he => h ▸ he
  have m2 : ∀ e, e ∈ decSet b t → e ∈ decSet a s := fun e he => h ▸ he
  cases s <;> cases t
  · have x1 := m1 (a.i, a.j) (by simp [decSet])
    have x2 := m1 (a.i', a.j') (by simp [decSet])
    simp only [decSet, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq] at x1 x2
    refine ⟨rect_ext ?_ ?_ ?_ ?_, rfl⟩ <;>
    rcases x1 with ⟨p1, q1⟩ | ⟨p1, q1⟩ <;> rcases x2 with ⟨p2, q2⟩ | ⟨p2, q2⟩ <;>
      simp only [Fin.ext_iff, Fin.lt_def] at * <;> omega
  · exfalso
    have x1 := m1 (a.i, a.j) (by simp [decSet])
    have x2 := m1 (a.i', a.j') (by simp [decSet])
    simp only [decSet, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq] at x1 x2
    rcases x1 with ⟨p1, q1⟩ | ⟨p1, q1⟩ <;> rcases x2 with ⟨p2, q2⟩ | ⟨p2, q2⟩ <;>
      simp only [Fin.ext_iff, Fin.lt_def] at * <;> omega
  · exfalso
    have x1 := m1 (a.i, a.j') (by simp [decSet])
    have x2 := m1 (a.i', a.j) (by simp [decSet])
    simp only [decSet, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq] at x1 x2
    rcases x1 with ⟨p1, q1⟩ | ⟨p1, q1⟩ <;> rcases x2 with ⟨p2, q2⟩ | ⟨p2, q2⟩ <;>
      simp only [Fin.ext_iff, Fin.lt_def] at * <;> omega
  · have x1 := m1 (a.i, a.j') (by simp [decSet])
    have x2 := m1 (a.i', a.j) (by simp [decSet])
    simp only [decSet, ↓reduceIte, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq] at x1 x2
    refine ⟨rect_ext ?_ ?_ ?_ ?_, rfl⟩ <;>
    rcases x1 with ⟨p1, q1⟩ | ⟨p1, q1⟩ <;> rcases x2 with ⟨p2, q2⟩ | ⟨p2, q2⟩ <;>
      simp only [Fin.ext_iff, Fin.lt_def] at * <;> omega

/-- `y` is obtained from `x` by the move `(a, s)`. -/
def Step (x y : Ω B) (a : Rectangle B) (s : Bool) : Prop :=
  Legal x a s ∧ ∀ i j, (cell y i j : ℤ) = (cell x i j : ℤ) + delta a s i j

theorem adj_iff_step (x y : Ω B) : Adj x y ↔ ∃ a s, Step x y a s := Iff.rfl

theorem step_symm {x y : Ω B} {a : Rectangle B} {s : Bool} (h : Step x y a s) :
    Step y x a (!s) := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [h.2 i j, delta_not]
    simp
  · rw [delta_not, h.2 i j]
    ring

theorem adj_symm {x y : Ω B} (h : Adj x y) : Adj y x := by
  obtain ⟨a, s, hs⟩ := h
  exact ⟨a, !s, step_symm hs⟩

theorem adj_comm (x y : Ω B) : Adj x y ↔ Adj y x := ⟨adj_symm, adj_symm⟩

theorem adj_irrefl (x : Ω B) : ¬ Adj x x := by
  rintro ⟨a, s, _, h⟩
  have := h a.i a.j
  rw [delta_ij] at this
  exact sgn_ne_zero s (by linarith)

theorem ne_of_adj {x y : Ω B} (h : Adj x y) : x ≠ y := by
  rintro rfl; exact adj_irrefl x h

theorem step_delta {x y : Ω B} {a : Rectangle B} {s : Bool} (h : Step x y a s)
    (i : Fin B.I) (j : Fin B.J) :
    delta a s i j = (cell y i j : ℤ) - (cell x i j : ℤ) := by
  rw [h.2 i j]; ring

theorem step_unique {x y : Ω B} {a b : Rectangle B} {s t : Bool}
    (ha : Step x y a s) (hb : Step x y b t) : a = b ∧ s = t :=
  eq_of_delta_eq fun i j => by rw [step_delta ha, step_delta hb]

theorem adj_existsUnique {x y : Ω B} (h : Adj x y) :
    ∃! p : Rectangle B × Bool, Step x y p.1 p.2 := by
  obtain ⟨a, s, hs⟩ := h
  refine ⟨(a, s), hs, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := step_unique hp hs
  exact Prod.ext h1 h2

/-- The set of decreased cells of an adjacent pair. -/
theorem step_decreasing {x y : Ω B} {a : Rectangle B} {s : Bool} (h : Step x y a s) :
    (Finset.univ.filter fun e : Fin B.I × Fin B.J => cell y e.1 e.2 < cell x e.1 e.2) =
      decSet a s := by
  rw [← filter_delta_neg]
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [step_delta h]
  omega

theorem step_decreasing_neg {x y : Ω B} {a : Rectangle B} {s : Bool} (h : Step x y a s) :
    (Finset.univ.filter fun e : Fin B.I × Fin B.J =>
        (cell y e.1 e.2 : ℤ) - cell x e.1 e.2 = -1) = decSet a s := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← step_delta h, delta_eq_neg_one_iff]

theorem step_unique_of_decreasing {x y x' y' : Ω B} {a b : Rectangle B} {s t : Bool}
    (ha : Step x y a s) (hb : Step x' y' b t)
    (h : (Finset.univ.filter fun e : Fin B.I × Fin B.J => cell y e.1 e.2 < cell x e.1 e.2) =
      (Finset.univ.filter fun e : Fin B.I × Fin B.J => cell y' e.1 e.2 < cell x' e.1 e.2)) :
    a = b ∧ s = t := by
  rw [step_decreasing ha, step_decreasing hb] at h
  exact eq_of_decSet_eq h

theorem decSet_pos {x : Ω B} {a : Rectangle B} {s : Bool} (h : Legal x a s)
    {e : Fin B.I × Fin B.J} (he : e ∈ decSet a s) : 0 < cell x e.1 e.2 := by
  have h1 := h e.1 e.2
  have h2 := (delta_eq_neg_one_iff a s e).2 he
  omega

theorem step_card_decreasing {x y : Ω B} {a : Rectangle B} {s : Bool} (h : Step x y a s) :
    (Finset.univ.filter fun e : Fin B.I × Fin B.J => cell y e.1 e.2 < cell x e.1 e.2).card = 2 := by
  rw [step_decreasing h, card_decSet]

end DG.B1
