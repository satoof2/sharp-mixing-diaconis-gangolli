import DG.Core
import Mathlib.Tactic

noncomputable section
open scoped BigOperators
namespace DG.K1
open DG

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `J = 2H - Id`. -/
def J (H : Kernel α) : Kernel α := fun x y => 2 * H x y - if x = y then 1 else 0

omit [DecidableEq α] in
theorem E_pi (f : α → ℝ) : E π f = (Fintype.card α : ℝ)⁻¹ * ∑ x, f x := by
  unfold E π
  rw [Finset.mul_sum]

omit [DecidableEq α] in
theorem colsum_one {H : Kernel α} (hstat : ∀ y, ∑ x, π x * H x y = π y) (y : α) :
    ∑ x, H x y = 1 := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by
    have : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨y⟩
    exact_mod_cast this.ne'
  have h := hstat y
  unfold π at h
  rw [← Finset.mul_sum] at h
  exact (mul_right_inj' (inv_ne_zero hc)).mp (h.trans (mul_one _).symm)

omit [DecidableEq α] in
theorem sq_wavg_le (w z : α → ℝ) (hw : ∀ y, 0 ≤ w y) (hs : ∑ y, w y = 1) :
    (∑ y, w y * z y) ^ 2 ≤ ∑ y, w y * z y ^ 2 := by
  have h0 : 0 ≤ ∑ y, w y * (z y - ∑ y, w y * z y) ^ 2 :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (sq_nonneg _)
  have hexp : ∑ y, w y * (z y - ∑ y, w y * z y) ^ 2 =
      ∑ y, w y * z y ^ 2 - 2 * (∑ y, w y * z y) * (∑ y, w y * z y)
        + (∑ y, w y * z y) ^ 2 * ∑ y, w y := by
    have hterm : ∀ y, w y * (z y - ∑ y, w y * z y) ^ 2 =
        w y * z y ^ 2 - 2 * (∑ y, w y * z y) * (w y * z y)
          + (∑ y, w y * z y) ^ 2 * w y := fun y => by ring
    rw [Finset.sum_congr rfl fun y _ => hterm y, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hexp, hs] at h0
  nlinarith

theorem J_apply_sum (H : Kernel α) (h : α → ℝ) (x : α) :
    ∑ y, J H x y * h y = 2 * act H h x - h x := by
  unfold J act E
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]

theorem J_nonneg {H : Kernel α} (hH : IsMarkov H) (hlazy : ∀ x, 1 / 2 ≤ H x x)
    (x y : α) : 0 ≤ J H x y := by
  unfold J
  by_cases hxy : x = y
  · subst hxy; simp only [if_true]; linarith [hlazy x]
  · simp only [hxy, if_false]; linarith [(hH x).1 y]

theorem J_rowsum {H : Kernel α} (hH : IsMarkov H) (x : α) : ∑ y, J H x y = 1 := by
  unfold J
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, (hH x).2]
  simp
  norm_num

theorem J_colsum {H : Kernel α} (hstat : ∀ y, ∑ x, π x * H x y = π y) (y : α) :
    ∑ x, J H x y = 1 := by
  unfold J
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, colsum_one hstat y]
  simp
  norm_num

/-- `∑ (Jh)² ≤ ∑ h²`. -/
theorem sum_Jsq_le {H : Kernel α} (hH : IsMarkov H) (hstat : ∀ y, ∑ x, π x * H x y = π y)
    (hlazy : ∀ x, 1 / 2 ≤ H x x) (h : α → ℝ) :
    ∑ x, (∑ y, J H x y * h y) ^ 2 ≤ ∑ x, h x ^ 2 := by
  calc ∑ x, (∑ y, J H x y * h y) ^ 2 ≤ ∑ x, ∑ y, J H x y * h y ^ 2 :=
        Finset.sum_le_sum fun x _ =>
          sq_wavg_le (J H x) h (J_nonneg hH hlazy x) (J_rowsum hH x)
    _ = ∑ y, (∑ x, J H x y) * h y ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul ..).symm
    _ = ∑ x, h x ^ 2 := by
        simp only [J_colsum hstat, one_mul]

omit [DecidableEq α] in
theorem act_sum {H : Kernel α} (hstat : ∀ y, ∑ x, π x * H x y = π y) (h : α → ℝ) :
    ∑ x, act H h x = ∑ x, h x := by
  unfold act E
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, colsum_one hstat y, one_mul]

omit [DecidableEq α] in
theorem dir_eq {H : Kernel α} (hH : IsMarkov H) (hstat : ∀ y, ∑ x, π x * H x y = π y)
    (h : α → ℝ) :
    Dir H h = (Fintype.card α : ℝ)⁻¹ *
      (∑ x, h x ^ 2 - ∑ x, h x * act H h x) := by
  unfold Dir
  have hrow : ∀ x, ∑ y, π x * H x y * (h x - h y) ^ 2 =
      (Fintype.card α : ℝ)⁻¹ * (h x ^ 2 - 2 * (h x * act H h x) + ∑ y, H x y * h y ^ 2) := by
    intro x
    have hr := (hH x).2
    unfold act E π
    have : ∀ y, (Fintype.card α : ℝ)⁻¹ * H x y * (h x - h y) ^ 2 =
        (Fintype.card α : ℝ)⁻¹ * (h x ^ 2 * H x y - 2 * (h x * (H x y * h y))
          + H x y * h y ^ 2) := fun y => by ring
    simp only [this, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hr, mul_one]
  have hcol : ∑ x, ∑ y, H x y * h y ^ 2 = ∑ y, h y ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, colsum_one hstat y, one_mul]
  simp only [hrow, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcol]
  ring

omit [DecidableEq α] in
theorem E_act {H : Kernel α} (hstat : ∀ y, ∑ x, π x * H x y = π y) (h : α → ℝ) :
    E π (act H h) = E π h := by
  rw [E_pi, E_pi, act_sum hstat]

/-- K1: for a lazy Markov kernel with uniform stationary distribution,
`Var π h − Var π (H h) ≥ Dir H h`. -/
theorem var_sub_var_act_ge_dir {H : Kernel α} (hH : IsMarkov H)
    (hstat : ∀ y, ∑ x, π x * H x y = π y) (hlazy : ∀ x, 1 / 2 ≤ H x x) (h : α → ℝ) :
    Dir H h ≤ Var π h - Var π (act H h) := by
  have hJ := sum_Jsq_le hH hstat hlazy h
  simp only [J_apply_sum] at hJ
  have key : ∑ x, (act H h x) ^ 2 ≤ ∑ x, h x * act H h x := by
    have hid : ∀ x, h x * act H h x - act H h x ^ 2 =
        (h x ^ 2 - (2 * act H h x - h x) ^ 2) / 4 := fun x => by ring
    have : 0 ≤ ∑ x, (h x * act H h x - act H h x ^ 2) := by
      simp only [hid, ← Finset.sum_div, Finset.sum_sub_distrib]
      linarith
    rw [Finset.sum_sub_distrib] at this
    linarith
  have hc : 0 ≤ (Fintype.card α : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  unfold Var
  rw [E_act hstat, dir_eq hH hstat, E_pi (fun x => h x ^ 2), E_pi (fun x => act H h x ^ 2)]
  nlinarith [mul_le_mul_of_nonneg_left key hc]

end DG.K1
