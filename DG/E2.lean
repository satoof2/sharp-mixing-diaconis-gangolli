import DG.Core
import DG.D1
import DG.E1
import Mathlib.Tactic

noncomputable section
set_option linter.unusedSectionVars false
open scoped BigOperators

namespace DG.E2
open DG

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Eigenvalues of a lazy kernel lie in `[0, 1]` -/

theorem act_const_mul (H : Kernel α) (c : ℝ) (g : α → ℝ) (x : α) :
    act H (fun y => c * g y) x = c * act H g x := by
  unfold act E; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- A point where `|f|` is maximal. -/
theorem exists_abs_max [Nonempty α] (f : α → ℝ) : ∃ x, ∀ y, |f y| ≤ |f x| := by
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ (fun y => |f y|)
    Finset.univ_nonempty
  exact ⟨x, fun y => hx y (Finset.mem_univ y)⟩

/-- For a lazy Markov kernel every eigenvalue `λ` of a nonzero function satisfies
`|2λ − 1| ≤ 1`. -/
theorem abs_two_mul_sub_one_le {H : Kernel α} (hM : IsMarkov H) (hL : ∀ x, 1 / 2 ≤ H x x)
    {f : α → ℝ} (hf : f ≠ 0) {lam : ℝ} (he : ∀ x, act H f x = lam * f x) :
    |2 * lam - 1| ≤ 1 := by
  have hne : Nonempty α := by
    by_contra h
    exact hf (funext fun x => (h ⟨x⟩).elim)
  obtain ⟨x, hx⟩ := exists_abs_max f
  have hfx : 0 < |f x| := by
    by_contra h
    apply hf; funext y
    have := hx y
    have : |f y| = 0 := le_antisymm (by linarith [abs_nonneg (f x)]) (abs_nonneg _)
    simpa using this
  set c : α → ℝ := fun y => 2 * H x y - if x = y then 1 else 0 with hc
  have hc0 : ∀ y, 0 ≤ c y := by
    intro y; simp only [hc]
    by_cases h : x = y
    · subst h; simp; linarith [hL x]
    · simp [h]; linarith [(hM x).1 y]
  have hcs : ∑ y, c y = 1 := by
    simp only [hc, Finset.sum_sub_distrib, ← Finset.mul_sum, (hM x).2,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    norm_num
  have hcf : ∑ y, c y * f y = (2 * lam - 1) * f x := by
    have h1 : ∑ y, c y * f y = 2 * act H f x - f x := by
      simp only [hc, act, E, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [h1, he x]; ring
  have hbound : |(2 * lam - 1) * f x| ≤ |f x| := by
    rw [← hcf]
    calc |∑ y, c y * f y| ≤ ∑ y, |c y * f y| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y, c y * |f y| := Finset.sum_congr rfl fun y _ => by
          rw [abs_mul, abs_of_nonneg (hc0 y)]
      _ ≤ ∑ y, c y * |f x| := Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hx y) (hc0 y)
      _ = |f x| := by rw [← Finset.sum_mul, hcs, one_mul]
  rw [abs_mul] at hbound
  by_contra h
  push_neg at h
  have : |f x| < |2 * lam - 1| * |f x| := by nlinarith
  linarith

theorem eigenvalue_nonneg {H : Kernel α} (hM : IsMarkov H) (hL : ∀ x, 1 / 2 ≤ H x x)
    {f : α → ℝ} (hf : f ≠ 0) {lam : ℝ} (he : ∀ x, act H f x = lam * f x) : 0 ≤ lam := by
  have := abs_le.mp (abs_two_mul_sub_one_le hM hL hf he); linarith

theorem eigenvalue_le_one {H : Kernel α} (hM : IsMarkov H) (hL : ∀ x, 1 / 2 ≤ H x x)
    {f : α → ℝ} (hf : f ≠ 0) {lam : ℝ} (he : ∀ x, act H f x = lam * f x) : lam ≤ 1 := by
  have := abs_le.mp (abs_two_mul_sub_one_le hM hL hf he); linarith

/-- Every mean-zero eigenvalue of a lazy Markov kernel is nonnegative. -/
theorem meanZeroEigenvalues_nonneg {H : Kernel α} (hM : IsMarkov H) (hL : ∀ x, 1 / 2 ≤ H x x)
    {v : ℝ} (hv : v ∈ meanZeroEigenvalues H) : 0 ≤ v := by
  obtain ⟨f, hf, -, he⟩ := hv
  exact eigenvalue_nonneg hM hL hf he

/-! ### Powers of an eigenfunction and the TV distance -/

theorem act_powK_eigen {H : Kernel α} {f : α → ℝ} {lam : ℝ}
    (he : ∀ x, act H f x = lam * f x) (t : ℕ) (x : α) :
    act (powK H t) f x = lam ^ t * f x := by
  induction t generalizing x with
  | zero => rw [D1.act_powK_zero]; simp
  | succ t ih =>
    rw [D1.act_powK_succ']
    have : act (powK H t) f = fun y => lam ^ t * f y := funext ih
    rw [this, act_const_mul, he x]; ring

/-- For `|f| ≤ 1`, the deviation of `H^t f (x)` from `E π f` is at most `2 dist H x t`. -/
theorem abs_act_powK_sub_E_le (H : Kernel α) {f : α → ℝ} (hb : ∀ y, |f y| ≤ 1)
    (x : α) (t : ℕ) : |act (powK H t) f x - E π f| ≤ 2 * dist H x t := by
  have e : act (powK H t) f x - E π f = ∑ y, (powK H t x y - π y) * f y := by
    simp only [act, E, sub_mul, Finset.sum_sub_distrib]
  rw [e, dist, mul_div_cancel₀ _ (two_ne_zero)]
  calc |∑ y, (powK H t x y - π y) * f y| ≤ ∑ y, |(powK H t x y - π y) * f y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, |powK H t x y - π y| := Finset.sum_le_sum fun y _ => by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hb y)

/-- A mean-zero eigenfunction normalised at its maximal point gives `|λ|^t ≤ 2 dist`. -/
theorem abs_pow_le_two_dist {H : Kernel α} {f : α → ℝ} {lam : ℝ}
    (he : ∀ x, act H f x = lam * f x) (hmean : E π f = 0)
    (hb : ∀ y, |f y| ≤ 1) {x : α} (hx : |f x| = 1) (t : ℕ) :
    |lam| ^ t ≤ 2 * dist H x t := by
  have h := abs_act_powK_sub_E_le H hb x t
  rwa [hmean, sub_zero, act_powK_eigen he, abs_mul, hx, mul_one, abs_pow] at h

/-- Any mean-zero eigenpair yields a start point with `|λ|^t ≤ 2 dist` for all `t`. -/
theorem exists_start_of_eigen {H : Kernel α} {g : α → ℝ} (hg : g ≠ 0) {lam : ℝ}
    (he : ∀ x, act H g x = lam * g x) (hmean : E π g = 0) :
    ∃ x, ∀ t : ℕ, |lam| ^ t ≤ 2 * dist H x t := by
  have hne : Nonempty α := by
    by_contra h
    exact hg (funext fun x => (h ⟨x⟩).elim)
  obtain ⟨x, hx⟩ := exists_abs_max g
  have hgx : 0 < |g x| := by
    by_contra h
    apply hg; funext y
    have : |g y| = 0 := le_antisymm (by linarith [hx y, abs_nonneg (g x)]) (abs_nonneg _)
    simpa using this
  set c := |g x|⁻¹ with hc
  have hc0 : 0 < c := inv_pos.mpr hgx
  set f : α → ℝ := fun y => c * g y with hf
  have hfe : ∀ y, act H f y = lam * f y := fun y => by
    simp only [hf]; rw [act_const_mul, he y]; ring
  have hfm : E π f = 0 := by
    have e : E π f = c * E π g := by
      simp only [hf, E, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e, hmean, mul_zero]
  have hfb : ∀ y, |f y| ≤ 1 := fun y => by
    show |c * g y| ≤ 1
    rw [abs_mul, abs_of_pos hc0, hc, inv_mul_le_iff₀ hgx, mul_one]; exact hx y
  have hfx : |f x| = 1 := by
    show |c * g x| = 1
    rw [abs_mul, abs_of_pos hc0, hc]; exact inv_mul_cancel₀ hgx.ne'
  exact ⟨x, abs_pow_le_two_dist hfe hfm hfb hfx⟩

/-! ### The second eigenvalue of a lazy symmetric kernel -/

section Lambda
variable [Nontrivial α] {H : Kernel α}

theorem lambdaTwo_mem (hM : IsMarkov H) (hS : ∀ x y, H x y = H y x) :
    lambdaTwo H ∈ meanZeroEigenvalues H :=
  (E1.lambdaTwo_isGreatest hM hS).1

theorem lambdaTwo_nonneg (hM : IsMarkov H) (hS : ∀ x y, H x y = H y x)
    (hL : ∀ x, 1 / 2 ≤ H x x) : 0 ≤ lambdaTwo H :=
  meanZeroEigenvalues_nonneg hM hL (lambdaTwo_mem hM hS)

theorem lambdaTwo_le_one (hM : IsMarkov H) (hS : ∀ x y, H x y = H y x)
    (hL : ∀ x, 1 / 2 ≤ H x x) : lambdaTwo H ≤ 1 := by
  obtain ⟨f, hf, -, he⟩ := lambdaTwo_mem hM hS
  exact eigenvalue_le_one hM hL hf he

/-- `|λ₂|^t ≤ 2 dist` from a single start point, for every `t` (no laziness needed). -/
theorem exists_start_abs (hM : IsMarkov H) (hS : ∀ x y, H x y = H y x) :
    ∃ x, ∀ t : ℕ, |lambdaTwo H| ^ t ≤ 2 * dist H x t := by
  obtain ⟨g, hg, hm, he⟩ := lambdaTwo_mem hM hS
  exact exists_start_of_eigen hg he hm

/-- E2: for a lazy symmetric Markov kernel, `λ₂^t ≤ 2 dist H x t` for a fixed start `x`. -/
theorem exists_start (hM : IsMarkov H) (hS : ∀ x y, H x y = H y x)
    (hL : ∀ x, 1 / 2 ≤ H x x) :
    ∃ x, ∀ t : ℕ, lambdaTwo H ^ t ≤ 2 * dist H x t := by
  obtain ⟨x, hx⟩ := exists_start_abs hM hS
  exact ⟨x, fun t => by simpa [abs_of_nonneg (lambdaTwo_nonneg hM hS hL)] using hx t⟩

/-- `λ₂^t ≤ 2 max_x dist H x t`. -/
theorem lambdaTwo_pow_le_two_sup_dist (hM : IsMarkov H) (hS : ∀ x y, H x y = H y x)
    (hL : ∀ x, 1 / 2 ≤ H x x) (t : ℕ) :
    lambdaTwo H ^ t ≤
      2 * Finset.univ.sup' Finset.univ_nonempty (fun x => dist H x t) := by
  obtain ⟨x, hx⟩ := exists_start hM hS hL
  exact (hx t).trans (mul_le_mul_of_nonneg_left
    (Finset.le_sup' (fun x => dist H x t) (Finset.mem_univ x)) (by norm_num))

theorem dist_tHit_le {H : Kernel α} {x : α} {ε : ℝ} (h : ∃ t, dist H x t ≤ ε) :
    dist H x (tHit H x ε) ≤ ε :=
  Nat.sInf_mem (s := {t | dist H x t ≤ ε}) h

theorem tHit_le_tMix (H : Kernel α) (x : α) (ε : ℝ) : tHit H x ε ≤ tMix H ε :=
  Finset.le_sup (f := fun x => tHit H x ε) (Finset.mem_univ x)

/-- If every start reaches distance `ε`, then `λ₂^{tMix} ≤ 2ε`. -/
theorem lambdaTwo_pow_tMix_le (hM : IsMarkov H) (hS : ∀ x y, H x y = H y x)
    (hL : ∀ x, 1 / 2 ≤ H x x) {ε : ℝ} (hhit : HitExists H ε) :
    lambdaTwo H ^ tMix H ε ≤ 2 * ε := by
  obtain ⟨x, hx⟩ := exists_start hM hS hL
  have h0 := lambdaTwo_nonneg hM hS hL
  have h1 := lambdaTwo_le_one hM hS hL
  calc lambdaTwo H ^ tMix H ε ≤ lambdaTwo H ^ tHit H x ε :=
        pow_le_pow_of_le_one h0 h1 (tHit_le_tMix H x ε)
    _ ≤ 2 * dist H x (tHit H x ε) := hx _
    _ ≤ 2 * ε := by linarith [dist_tHit_le (hhit x)]

end Lambda

end DG.E2
