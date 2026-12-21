import DG.Core
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
set_option linter.unusedSectionVars false
open scoped BigOperators
open Classical
namespace DG.P1
open DG

variable {α ι : Type*} [Fintype α] [DecidableEq α]

/-- Point mass at `x`. -/
def pt (x : α) (z : α) : ℝ := if z = x then 1 else 0

/-- Distribution after `t` steps from `x`. -/
def pArr (H : Kernel α) (x : α) : ℕ → α → ℝ
  | 0 => pt x
  | t + 1 => fun z => ∑ y, pArr H x t y * H y z

/-- Singly weighted array. -/
def bArr (H : Kernel α) (w : ι → α → α → ℝ) (x : α) : ℕ → ι → α → ℝ
  | 0 => fun _ => pt x
  | t + 1 => fun e z => ∑ y, bArr H w x t e y * H y z * w e y z

/-- Doubly weighted array. -/
def cArr (H : Kernel α) (w : ι → α → α → ℝ) (x : α) : ℕ → ι → ι → α → ℝ
  | 0 => fun _ _ => pt x
  | t + 1 => fun e f z => ∑ y, cArr H w x t e f y * H y z * (w e y z * w f y z)

/-- The quadratic form at an endpoint. -/
def quad (H : Kernel α) (w : ι → α → α → ℝ) (x : α) (A : Finset ι)
    (t : ℕ) (d : ℝ) (h : ι → ℝ) (z : α) : ℝ :=
  d ^ 2 * pArr H x t z + 2 * d * ∑ e ∈ A, h e * bArr H w x t e z +
    ∑ e ∈ A, ∑ f ∈ A, h e * h f * cArr H w x t e f z

variable (H : Kernel α) (w : ι → α → α → ℝ) (x : α)

theorem pArr_eq_powK (t : ℕ) (z : α) : pArr H x t z = powK H t x z := by
  induction t generalizing z with
  | zero => simp [pArr, pt, powK, Matrix.one_apply, eq_comm]
  | succ t ih =>
    simp only [pArr, ih]
    simp only [powK, pow_succ, Matrix.mul_apply, Matrix.of_apply]

theorem quad_zero (A : Finset ι) (d : ℝ) (h : ι → ℝ) (z : α) :
    quad H w x A 0 d h z = pt x z * (d + ∑ e ∈ A, h e) ^ 2 := by
  unfold quad
  simp only [pArr, bArr, cArr]
  rw [← Finset.sum_mul]
  have : (∑ e ∈ A, ∑ f ∈ A, h e * h f * pt x z) = (∑ e ∈ A, h e) ^ 2 * pt x z := by
    simp_rw [← Finset.sum_mul]; rw [sq, Finset.sum_mul_sum]
  rw [this]; ring

theorem quad_succ (A : Finset ι) (t : ℕ) (d : ℝ) (h : ι → ℝ) (z : α) :
    quad H w x A (t + 1) d h z =
      ∑ y, H y z * quad H w x A t d (fun e => h e * w e y z) y := by
  unfold quad
  simp only [pArr, bArr, cArr]
  simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  rw [Finset.sum_comm (s := A) (t := Finset.univ)]
  congr 1
  · congr 1
    · apply Finset.sum_congr rfl; intro y _; ring
    · apply Finset.sum_congr rfl; intro y _
      apply Finset.sum_congr rfl; intro e _; ring
  · rw [Finset.sum_congr rfl fun e _ => Finset.sum_comm, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro e _
    apply Finset.sum_congr rfl; intro f _; ring

/-- The quadratic form is nonnegative at every endpoint, for all real coefficients. -/
theorem quad_nonneg (hH : ∀ y z, 0 ≤ H y z) (A : Finset ι) (t : ℕ) :
    ∀ (d : ℝ) (h : ι → ℝ) (z : α), 0 ≤ quad H w x A t d h z := by
  induction t with
  | zero =>
    intro d h z
    rw [quad_zero]
    unfold pt; split_ifs <;> positivity
  | succ t ih =>
    intro d h z
    rw [quad_succ]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hH y z) (ih _ _ _)

/-- A nonnegative real quadratic gives the discriminant bound. -/
theorem sq_le_of_quad {p B C : ℝ} (hp : 0 ≤ p)
    (h : ∀ d : ℝ, 0 ≤ d ^ 2 * p + 2 * d * B + C) : B ^ 2 ≤ p * C := by
  rcases hp.lt_or_eq with hp | hp
  · have := h (-B / p)
    have e : (-B / p) ^ 2 * p + 2 * (-B / p) * B + C = C - B ^ 2 / p := by
      field_simp; ring
    rw [e] at this
    have := (div_le_iff₀ hp).1 (sub_nonneg.1 this)
    linarith
  · subst hp
    by_contra hB
    have hB0 : B ≠ 0 := by rintro rfl; simp at hB
    have := h (-(C + 1) / (2 * B))
    have e : (-(C + 1) / (2 * B)) ^ 2 * 0 + 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by
      field_simp; ring
    rw [e] at this; linarith

theorem pArr_nonneg (hH : ∀ y z, 0 ≤ H y z) (t : ℕ) (z : α) : 0 ≤ pArr H x t z := by
  induction t generalizing z with
  | zero => unfold pArr pt; split_ifs <;> norm_num
  | succ t ih => exact Finset.sum_nonneg fun y _ => mul_nonneg (ih y) (hH y z)

theorem bArr_nonneg (hH : ∀ y z, 0 ≤ H y z) (hw : ∀ e y z, 0 ≤ w e y z)
    (t : ℕ) (e : ι) (z : α) : 0 ≤ bArr H w x t e z := by
  induction t generalizing z with
  | zero => unfold bArr pt; split_ifs <;> norm_num
  | succ t ih =>
    exact Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (ih y) (hH y z)) (hw e y z)

theorem cArr_nonneg (hH : ∀ y z, 0 ≤ H y z) (hw : ∀ e y z, 0 ≤ w e y z)
    (t : ℕ) (e f : ι) (z : α) : 0 ≤ cArr H w x t e f z := by
  induction t generalizing z with
  | zero => unfold cArr pt; split_ifs <;> norm_num
  | succ t ih =>
    exact Finset.sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (ih y) (hH y z)) (mul_nonneg (hw e y z) (hw f y z))

theorem bArr_le_pArr (hH : ∀ y z, 0 ≤ H y z) (hw : ∀ e y z, 0 ≤ w e y z)
    (hw1 : ∀ e y z, w e y z ≤ 1) (t : ℕ) (e : ι) (z : α) :
    bArr H w x t e z ≤ pArr H x t z := by
  induction t generalizing z with
  | zero => simp [bArr, pArr]
  | succ t ih =>
    simp only [bArr, pArr]
    apply Finset.sum_le_sum; intro y _
    have hb := bArr_nonneg H w x hH hw t e y
    calc bArr H w x t e y * H y z * w e y z ≤ bArr H w x t e y * H y z * 1 :=
          mul_le_mul_of_nonneg_left (hw1 e y z) (mul_nonneg hb (hH y z))
      _ ≤ pArr H x t y * H y z := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right (ih y) (hH y z)

theorem cArr_le_bArr (hH : ∀ y z, 0 ≤ H y z) (hw : ∀ e y z, 0 ≤ w e y z)
    (hw1 : ∀ e y z, w e y z ≤ 1) (t : ℕ) (e f : ι) (z : α) :
    cArr H w x t e f z ≤ bArr H w x t e z := by
  induction t generalizing z with
  | zero => simp [bArr, cArr]
  | succ t ih =>
    simp only [bArr, cArr]
    apply Finset.sum_le_sum; intro y _
    have hc := cArr_nonneg H w x hH hw t e f y
    have h1 : w e y z * w f y z ≤ w e y z := by
      have := mul_le_mul_of_nonneg_left (hw1 f y z) (hw e y z); simpa using this
    calc cArr H w x t e f y * H y z * (w e y z * w f y z)
          ≤ cArr H w x t e f y * H y z * w e y z :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hc (hH y z))
      _ ≤ bArr H w x t e y * H y z * w e y z :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ih y) (hH y z)) (hw e y z)

/-- If a cell is positive initially and a weighted step never leaves positivity,
the singly weighted array is supported where the cell is positive. -/
theorem bArr_support (pos : ι → α → Prop) (e : ι) (hx : pos e x)
    (hstep : ∀ y z, H y z * w e y z ≠ 0 → pos e y → pos e z)
    (t : ℕ) (z : α) (hz : bArr H w x t e z ≠ 0) : pos e z := by
  induction t generalizing z with
  | zero =>
    simp only [bArr, pt] at hz
    split_ifs at hz with h
    · exact h ▸ hx
    · exact absurd rfl hz
  | succ t ih =>
    simp only [bArr] at hz
    obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    have hb : bArr H w x t e y ≠ 0 := fun h0 => hy (by simp [h0])
    have hHw : H y z * w e y z ≠ 0 := fun h0 => hy (by rw [mul_assoc, h0, mul_zero])
    exact hstep y z hHw (ih y hb)

theorem sum_pArr (hrow : ∀ y, ∑ z, H y z = 1) (t : ℕ) : ∑ z, pArr H x t z = 1 := by
  induction t with
  | zero => simp [pArr, pt]
  | succ t ih =>
    simp only [pArr]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hrow, mul_one, ih]

theorem sum_bArr (e : ι) (β : ℝ) (hrow : ∀ y, ∑ z, H y z * w e y z = β) (t : ℕ) :
    ∑ z, bArr H w x t e z = β ^ t := by
  induction t with
  | zero => simp [bArr, pt]
  | succ t ih =>
    simp only [bArr]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, hrow]
    rw [← Finset.sum_mul, ih, pow_succ]

theorem sum_cArr_le (hH : ∀ y z, 0 ≤ H y z) (hw : ∀ e y z, 0 ≤ w e y z)
    (e f : ι) (r : ℝ) (hrow : ∀ y, ∑ z, H y z * (w e y z * w f y z) ≤ r) (t : ℕ) :
    ∑ z, cArr H w x t e f z ≤ r ^ t := by
  have hr : 0 ≤ r := le_trans (Finset.sum_nonneg fun z _ =>
    mul_nonneg (hH x z) (mul_nonneg (hw e x z) (hw f x z))) (hrow x)
  induction t with
  | zero => simp [cArr, pt]
  | succ t ih =>
    simp only [cArr]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum]
    calc ∑ y, cArr H w x t e f y * ∑ z, H y z * (w e y z * w f y z)
        ≤ ∑ y, cArr H w x t e f y * r :=
          Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (hrow y) (cArr_nonneg H w x hH hw t e f y)
      _ = (∑ y, cArr H w x t e f y) * r := by rw [Finset.sum_mul]
      _ ≤ r ^ t * r := mul_le_mul_of_nonneg_right ih hr
      _ = r ^ (t + 1) := (pow_succ r t).symm

/-- Endpoint discriminant: `B² ≤ p C` with `B = Σ_{e∈A} b_e`, `C = Σ_{e,f∈A} c_ef`. -/
theorem B_sq_le (hH : ∀ y z, 0 ≤ H y z) (A : Finset ι) (t : ℕ) (z : α) :
    (∑ e ∈ A, bArr H w x t e z) ^ 2 ≤
      pArr H x t z * ∑ e ∈ A, ∑ f ∈ A, cArr H w x t e f z := by
  apply sq_le_of_quad (pArr_nonneg H x hH t z)
  intro d
  have := quad_nonneg H w x hH A t d (fun _ => 1) z
  simpa [quad] using this

/-- Abstract second-moment event bound on a finite space. -/
theorem event_le_of_quad {β : Type*} [Fintype β] (p B C Zc : β → ℝ) (μ : ℝ) (hμ : 0 < μ)
    (hq : ∀ z d, 0 ≤ d ^ 2 * p z + 2 * d * B z + C z) (hp : ∀ z, 0 ≤ p z)
    (hBZ : ∀ z, B z ≤ p z * Zc z) (hpsum : ∑ z, p z = 1) (hBsum : ∑ z, B z = μ) :
    ∑ z ∈ Finset.univ.filter (fun z => Zc z < μ / 2), p z ≤
      4 * ((∑ z, C z) - μ ^ 2) / μ ^ 2 := by
  have hμ2 : 0 < μ ^ 2 := by positivity
  -- pointwise
  have key : ∀ z, Zc z < μ / 2 → μ ^ 2 * p z / 4 ≤ C z - 2 * μ * B z + μ ^ 2 * p z := by
    intro z hz
    have hsq := sq_le_of_quad (hp z) (hq z)
    have hB : B z ≤ p z * (μ / 2) :=
      (hBZ z).trans (mul_le_mul_of_nonneg_left hz.le (hp z))
    rcases (hp z).lt_or_eq with hpz | hpz
    · -- (B - μp)^2 ≥ (μp/2)^2, and C ≥ B²/p
      have h1 : μ * p z / 2 ≤ μ * p z - B z := by linarith
      have h2 : (μ * p z / 2) ^ 2 ≤ (μ * p z - B z) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have h3 : p z * (μ ^ 2 * p z / 4) ≤ p z * (C z - 2 * μ * B z + μ ^ 2 * p z) := by
        nlinarith
      exact le_of_mul_le_mul_left h3 hpz
    · rw [← hpz] at hB hsq ⊢
      have hC : 0 ≤ C z := by have := hq z 0; simpa using this
      nlinarith
  have nonneg : ∀ z, 0 ≤ C z - 2 * μ * B z + μ ^ 2 * p z := by
    intro z
    have := hq z (-μ); nlinarith
  have hsum : ∑ z, (C z - 2 * μ * B z + μ ^ 2 * p z) = (∑ z, C z) - μ ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hpsum, hBsum]; ring
  rw [le_div_iff₀ hμ2]
  calc (∑ z ∈ Finset.univ.filter (fun z => Zc z < μ / 2), p z) * μ ^ 2
      = 4 * ∑ z ∈ Finset.univ.filter (fun z => Zc z < μ / 2), μ ^ 2 * p z / 4 := by
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro z _; ring
    _ ≤ 4 * ∑ z ∈ Finset.univ.filter (fun z => Zc z < μ / 2),
          (C z - 2 * μ * B z + μ ^ 2 * p z) := by
        gcongr with z hz
        exact key z (Finset.mem_filter.1 hz).2
    _ ≤ 4 * ∑ z, (C z - 2 * μ * B z + μ ^ 2 * p z) := by
        gcongr
        all_goals first
          | exact fun z _ _ => nonneg z
          | exact Finset.subset_univ _
    _ = 4 * ((∑ z, C z) - μ ^ 2) := by rw [hsum]

/-- Bound on the observed count: `B ≤ p · Z`. -/
theorem B_le_pZ (hH : ∀ y z, 0 ≤ H y z) (hw : ∀ e y z, 0 ≤ w e y z)
    (hw1 : ∀ e y z, w e y z ≤ 1) (A : Finset ι) (pos : ι → α → Prop) (t : ℕ) (z : α)
    (hsupp : ∀ e ∈ A, bArr H w x t e z ≠ 0 → pos e z) :
    ∑ e ∈ A, bArr H w x t e z ≤
      pArr H x t z * ((A.filter fun e => pos e z).card : ℝ) := by
  rw [← Finset.sum_filter_add_sum_filter_not A (fun e => pos e z)]
  have h0 : ∑ e ∈ A.filter (fun e => ¬ pos e z), bArr H w x t e z = 0 := by
    apply Finset.sum_eq_zero; intro e he
    rw [Finset.mem_filter] at he
    by_contra h; exact he.2 (hsupp e he.1 h)
  rw [h0, add_zero, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun e _ => bArr_le_pArr H w x hH hw hw1 t e z

/-- Sum of the doubly weighted arrays over `A × A`. -/
theorem sum_C_le (hH : ∀ y z, 0 ≤ H y z) (hw : ∀ e y z, 0 ≤ w e y z)
    (hw1 : ∀ e y z, w e y z ≤ 1) (A : Finset ι) (β r : ℝ)
    (hb : ∀ e ∈ A, ∀ y, ∑ z, H y z * w e y z = β)
    (hc : ∀ e ∈ A, ∀ f ∈ A, e ≠ f → ∀ y, ∑ z, H y z * (w e y z * w f y z) ≤ r) (t : ℕ) :
    ∑ z, ∑ e ∈ A, ∑ f ∈ A, cArr H w x t e f z ≤
      A.card * β ^ t + (A.card * (A.card - 1) : ℝ) * r ^ t := by
  rw [Finset.sum_comm]
  have : ∀ e ∈ A, ∑ z, ∑ f ∈ A, cArr H w x t e f z ≤ β ^ t + ((A.card : ℝ) - 1) * r ^ t := by
    intro e he
    rw [Finset.sum_comm, ← Finset.add_sum_erase A _ he]
    have h1 : ∑ z, cArr H w x t e e z ≤ β ^ t := by
      rw [← sum_bArr H w x e β (hb e he) t]
      exact Finset.sum_le_sum fun z _ => cArr_le_bArr H w x hH hw hw1 t e e z
    have h2 : ∑ f ∈ A.erase e, ∑ z, cArr H w x t e f z ≤ ∑ f ∈ A.erase e, r ^ t :=
      Finset.sum_le_sum fun f hf => sum_cArr_le H w x hH hw e f r
        (hc e he f (Finset.mem_of_mem_erase hf) (Finset.ne_of_mem_erase hf).symm) t
    rw [Finset.sum_const, Finset.card_erase_of_mem he, nsmul_eq_mul] at h2
    have hcard : 1 ≤ A.card := Finset.card_pos.2 ⟨e, he⟩
    rw [Nat.cast_sub hcard, Nat.cast_one] at h2
    linarith
  calc ∑ e ∈ A, ∑ z, ∑ f ∈ A, cArr H w x t e f z
      ≤ ∑ e ∈ A, (β ^ t + ((A.card : ℝ) - 1) * r ^ t) := Finset.sum_le_sum this
    _ = A.card * β ^ t + (A.card * (A.card - 1) : ℝ) * r ^ t := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Second-moment bound on the event that fewer than `μ/2` cells of `A` are positive,
with `μ = |A| β^t`. -/
theorem event_bound (hH : ∀ y z, 0 ≤ H y z) (hrow : ∀ y, ∑ z, H y z = 1)
    (hw : ∀ e y z, 0 ≤ w e y z) (hw1 : ∀ e y z, w e y z ≤ 1)
    (A : Finset ι) (pos : ι → α → Prop) (β r : ℝ) (hβ : 0 < β) (hr : 0 ≤ r) (hA : 0 < A.card)
    (hb : ∀ e ∈ A, ∀ y, ∑ z, H y z * w e y z = β)
    (hc : ∀ e ∈ A, ∀ f ∈ A, e ≠ f → ∀ y, ∑ z, H y z * (w e y z * w f y z) ≤ r)
    (hx : ∀ e ∈ A, pos e x)
    (hstep : ∀ e ∈ A, ∀ y z, H y z * w e y z ≠ 0 → pos e y → pos e z) (t : ℕ) :
    ∑ z ∈ Finset.univ.filter
        (fun z => ((A.filter fun e => pos e z).card : ℝ) < A.card * β ^ t / 2),
        pArr H x t z ≤
      4 / (A.card * β ^ t) + 4 * ((r / β ^ 2) ^ t - 1) := by
  set m : ℝ := (A.card : ℝ)
  have hm : 0 < m := by simp [m, hA]
  have hbt : 0 < β ^ t := pow_pos hβ t
  set μ := m * β ^ t with hμdef
  have hμ : 0 < μ := mul_pos hm hbt
  set B : α → ℝ := fun z => ∑ e ∈ A, bArr H w x t e z
  set C : α → ℝ := fun z => ∑ e ∈ A, ∑ f ∈ A, cArr H w x t e f z
  have hq : ∀ z d, 0 ≤ d ^ 2 * pArr H x t z + 2 * d * B z + C z := fun z d => by
    have := quad_nonneg H w x hH A t d (fun _ => 1) z
    simpa [quad, B, C] using this
  have hBsum : ∑ z, B z = μ := by
    simp only [B]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun e he => sum_bArr H w x e β (hb e he) t,
      Finset.sum_const, nsmul_eq_mul]
  have hBZ : ∀ z, B z ≤ pArr H x t z * ((A.filter fun e => pos e z).card : ℝ) :=
    fun z => B_le_pZ H w x hH hw hw1 A pos t z fun e he =>
      bArr_support H w x pos e (hx e he) (hstep e he) t z
  have h1 := event_le_of_quad (pArr H x t) B C
    (fun z => ((A.filter fun e => pos e z).card : ℝ)) μ hμ hq (pArr_nonneg H x hH t)
    hBZ (sum_pArr H x hrow t) hBsum
  have hC : ∑ z, C z ≤ μ + (m * (m - 1)) * r ^ t := sum_C_le H w x hH hw hw1 A β r hb hc t
  have hrt : 0 ≤ r ^ t := pow_nonneg hr t
  have hmm : m * (m - 1) ≤ m ^ 2 := by nlinarith
  refine h1.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have e1 : (4 / μ + 4 * ((r / β ^ 2) ^ t - 1)) * μ ^ 2
      = 4 * μ + 4 * (m ^ 2 * r ^ t) - 4 * μ ^ 2 := by
    rw [div_pow, ← pow_mul, mul_comm 2 t, pow_mul, hμdef]
    field_simp; ring
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_right hmm hrt]

end DG.P1
