import DG.B3
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max

noncomputable section
open scoped BigOperators
namespace DG.B4
open DG
variable {D : ℕ} {B : Margins D}
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable

/-! Rectangles and their number. -/

theorem min'_pair {n : ℕ} {a b : Fin n} (h : a < b) :
    ({a, b} : Finset (Fin n)).min' (Finset.insert_nonempty a {b}) = a := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (by simp)
  · exact Finset.le_min' _ _ _ (by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact le_rfl
      · exact h.le)

theorem max'_pair {n : ℕ} {a b : Fin n} (h : a < b) :
    ({a, b} : Finset (Fin n)).max' (Finset.insert_nonempty a {b}) = b := by
  apply le_antisymm
  · exact Finset.max'_le _ _ _ (by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact h.le
      · exact le_rfl)
  · exact Finset.le_max' _ _ (by simp)

theorem nonempty_of_card_two {n : ℕ} {s : Finset (Fin n)} (h : s.card = 2) : s.Nonempty :=
  Finset.card_pos.mp (by omega)

/-- Increasing pairs are two-element subsets. -/
def ltPairEquiv (n : ℕ) :
    {p : Fin n × Fin n // p.1 < p.2} ≃ {s : Finset (Fin n) // s.card = 2} where
  toFun p := ⟨{p.1.1, p.1.2}, Finset.card_pair p.2.ne⟩
  invFun s := ⟨(s.1.min' (nonempty_of_card_two s.2), s.1.max' (nonempty_of_card_two s.2)),
    Finset.min'_lt_max'_of_card _ (by rw [s.2]; norm_num)⟩
  left_inv p := by
    obtain ⟨⟨a, b⟩, h⟩ := p
    apply Subtype.ext
    simp only
    exact Prod.ext (min'_pair h) (max'_pair h)
  right_inv s := by
    obtain ⟨s, hs⟩ := s
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs
    apply Subtype.ext
    simp only
    rcases lt_or_gt_of_ne hxy with h | h
    · rw [min'_pair h, max'_pair h]
    · have e : ({x, y} : Finset (Fin n)) = {y, x} := Finset.pair_comm x y
      simp only [e, min'_pair h, max'_pair h]

theorem card_ltPair (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n.choose 2 := by
  rw [Fintype.card_congr (ltPairEquiv n), Fintype.card_finset_len, Fintype.card_fin]

/-- A rectangle is an increasing row pair and an increasing column pair. -/
def rectEquiv (B : Margins D) :
    Rectangle B ≃ {p : Fin B.I × Fin B.I // p.1 < p.2} × {p : Fin B.J × Fin B.J // p.1 < p.2} where
  toFun a := (⟨(a.i, a.i'), a.hi⟩, ⟨(a.j, a.j'), a.hj⟩)
  invFun p := ⟨p.1.1.1, p.1.1.2, p.2.1.1, p.2.1.2, p.1.2, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (B : Margins D) : Fintype (Rectangle B) := Fintype.ofEquiv _ (rectEquiv B).symm

instance (B : Margins D) : DecidableEq (Rectangle B) := Classical.decEq _

theorem card_rectangle (B : Margins D) : Fintype.card (Rectangle B) = R B := by
  rw [Fintype.card_congr (rectEquiv B), Fintype.card_prod, card_ltPair, card_ltPair]
  rfl

/-! The proposal rule. -/

/-- Outcome of the move `(a, s)` from `x`: the moved table if legal, else `x`. -/
def target (x : Ω B) (a : Rectangle B) (s : Bool) : Ω B :=
  if h : Legal x a s then Classical.choose (B3.exists_step h) else x

theorem target_step {x : Ω B} {a : Rectangle B} {s : Bool} (h : Legal x a s) :
    B1.Step x (target x a s) a s := by
  unfold target
  rw [dif_pos h]
  exact Classical.choose_spec (B3.exists_step h)

theorem target_illegal {x : Ω B} {a : Rectangle B} {s : Bool} (h : ¬ Legal x a s) :
    target x a s = x := by
  unfold target
  rw [dif_neg h]

theorem target_eq_iff {x y : Ω B} (hxy : x ≠ y) (a : Rectangle B) (s : Bool) :
    target x a s = y ↔ B1.Step x y a s := by
  by_cases h : Legal x a s
  · constructor
    · rintro rfl
      exact target_step h
    · intro hy
      exact B3.step_target_unique (target_step h) hy
  · rw [target_illegal h]
    exact ⟨fun e => absurd e hxy, fun hy => absurd hy.1 h⟩

/-- The lazy proposal chain `P`: hold with probability `1/2`, otherwise pick a rectangle
uniformly and an independent fair sign, and hold if the move is illegal. For `R = 0`
there is no rectangle, and `P` is taken to be the identity kernel. -/
def P (B : Margins D) : Kernel (Ω B) := fun x y =>
  if R B = 0 then (if x = y then 1 else 0) else
    (1 / 2) * (if x = y then 1 else 0) +
      (1 / 2) * ∑ a : Rectangle B, (1 / (R B : ℝ)) *
        ∑ s : Bool, (1 / 2) * (if target x a s = y then 1 else 0)

theorem P_of_R_eq_zero (h : R B = 0) (x y : Ω B) :
    P B x y = if x = y then 1 else 0 := by
  unfold P; rw [if_pos h]

theorem P_of_R_pos (h : 0 < R B) (x y : Ω B) :
    P B x y = (1 / 2) * (if x = y then 1 else 0) +
      ((Finset.univ.filter fun p : Rectangle B × Bool => target x p.1 p.2 = y).card : ℝ) /
        (4 * (R B : ℝ)) := by
  unfold P
  rw [if_neg h.ne']
  have hR : (R B : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  congr 1
  rw [Finset.card_filter, Nat.cast_sum, ← Finset.univ_product_univ, Finset.sum_product,
    Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · field_simp
    ring
  · simp

theorem P_offdiag (h : 0 < R B) {x y : Ω B} (hxy : x ≠ y) :
    P B x y = if Adj x y then 1 / (4 * (R B : ℝ)) else 0 := by
  rw [P_of_R_pos h, if_neg hxy, mul_zero, zero_add]
  have hset : (Finset.univ.filter fun p : Rectangle B × Bool => target x p.1 p.2 = y) =
      Finset.univ.filter fun p : Rectangle B × Bool => B1.Step x y p.1 p.2 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact target_eq_iff hxy p.1 p.2
  rw [hset]
  split_ifs with hadj
  · obtain ⟨p, hp, hu⟩ := B1.adj_existsUnique hadj
    have : (Finset.univ.filter fun q : Rectangle B × Bool => B1.Step x y q.1 q.2) = {p} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨hu q, fun e => e ▸ hp⟩
    rw [this, Finset.card_singleton, Nat.cast_one]
  · have : (Finset.univ.filter fun q : Rectangle B × Bool => B1.Step x y q.1 q.2) = ∅ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty, iff_false]
      exact fun hq => hadj ⟨q.1, q.2, hq⟩
    rw [this, Finset.card_empty, Nat.cast_zero, zero_div]

theorem P_row_sum (x : Ω B) : ∑ y, P B x y = 1 := by
  by_cases h : R B = 0
  · simp_rw [P_of_R_eq_zero h]
    simp
  · have hpos : 0 < R B := Nat.pos_of_ne_zero h
    simp_rw [P_of_R_pos hpos]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Nat.cast_sum]
    have hc : ∑ y, (Finset.univ.filter fun p : Rectangle B × Bool => target x p.1 p.2 = y).card
        = 2 * R B := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := fun p : Rectangle B × Bool => target x p.1 p.2)
        (fun _ _ => Finset.mem_univ _)]
      rw [Finset.card_univ, Fintype.card_prod, card_rectangle, Fintype.card_bool, mul_comm]
    rw [hc]
    have hR : (R B : ℝ) ≠ 0 := by exact_mod_cast h
    rw [← Finset.mul_sum, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    push_cast
    field_simp
    ring

theorem K_row_sum (x : Ω B) : ∑ y, K B x y = 1 := B3.KF_row_sum _ x

/-- Proposal rule and `K` agree when `R > 0`. -/
theorem P_eq_K_of_R_pos (h : 0 < R B) : P B = K B := by
  funext x y
  by_cases hxy : x = y
  · subst hxy
    have hP := P_row_sum (B := B) x
    have hK := K_row_sum (B := B) x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at hP hK
    have hoff : ∑ y ∈ Finset.univ.erase x, P B x y = ∑ y ∈ Finset.univ.erase x, K B x y := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have hne : x ≠ y := (Finset.ne_of_mem_erase hy).symm
      rw [P_offdiag h hne]
      unfold K KF
      rw [if_neg hne]
    linarith
  · rw [P_offdiag h hxy]
    unfold K KF
    rw [if_neg hxy]

/-- For `R = 0` both kernels are the identity. -/
theorem K_of_R_eq_zero (h : R B = 0) (x y : Ω B) :
    K B x y = if x = y then 1 else 0 := by
  unfold K KF
  rw [h]
  simp

theorem P_eq_K (B : Margins D) : P B = K B := by
  by_cases h : R B = 0
  · funext x y
    rw [P_of_R_eq_zero h, K_of_R_eq_zero h]
  · exact P_eq_K_of_R_pos (Nat.pos_of_ne_zero h)

theorem P_legal_step (h : 0 < R B) {x : Ω B} {a : Rectangle B} {s : Bool} (hl : Legal x a s) :
    P B x (target x a s) = 1 / (4 * (R B : ℝ)) := by
  have hst := target_step hl
  have hne : x ≠ target x a s := B1.ne_of_adj ⟨a, s, hst⟩
  rw [P_offdiag h hne, if_pos ⟨a, s, hst⟩]

end DG.B4
