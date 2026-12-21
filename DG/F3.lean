import DG.Core
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open scoped BigOperators
namespace DG.F3
open DG

/-! ### 実数の補題 -/

/-- 0 ≤ h ≤ h + g のとき φ(h) + φ(g) ≤ φ(h + g)（φ(y) = y log y）。 -/
theorem mul_log_add_le {h g : ℝ} (hh : 0 ≤ h) (hg : 0 ≤ g) :
    h * Real.log h + g * Real.log g ≤ (h + g) * Real.log (h + g) := by
  have k1 : h * Real.log h ≤ h * Real.log (h + g) := by
    rcases hh.eq_or_lt with e | e
    · subst e; simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log e (by linarith)) hh
  have k2 : g * Real.log g ≤ g * Real.log (h + g) := by
    rcases hg.eq_or_lt with e | e
    · subst e; simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log e (by linarith)) hg
  nlinarith

/-- 二点の Jensen: (a+b) log(a+b) − a log a − b log b ≤ (a+b) log 2。 -/
theorem mass_split_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) * Real.log (a + b) - a * Real.log a - b * Real.log b
      ≤ (a + b) * Real.log 2 := by
  rcases ha.eq_or_lt with e | ha'
  · subst e; simp
    rcases hb.eq_or_lt with e | hb'
    · subst e; simp
    · exact mul_nonneg hb'.le (Real.log_nonneg (by norm_num))
  rcases hb.eq_or_lt with e | hb'
  · subst e; simp; exact mul_nonneg ha'.le (Real.log_nonneg (by norm_num))
  have hm : 0 < a + b := by linarith
  have l1 : Real.log ((a + b) / (2 * a)) ≤ (a + b) / (2 * a) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hm (by linarith))
  have l2 : Real.log ((a + b) / (2 * b)) ≤ (a + b) / (2 * b) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hm (by linarith))
  rw [Real.log_div hm.ne' (by positivity), Real.log_mul (by norm_num) ha'.ne'] at l1
  rw [Real.log_div hm.ne' (by positivity), Real.log_mul (by norm_num) hb'.ne'] at l2
  have m1 := mul_le_mul_of_nonneg_left l1 ha'.le
  have m2 := mul_le_mul_of_nonneg_left l2 hb'.le
  have e1 : a * ((a + b) / (2 * a) - 1) = (a + b) / 2 - a := by field_simp; ring
  have e2 : b * ((a + b) / (2 * b) - 1) = (a + b) / 2 - b := by field_simp; ring
  rw [e1] at m1; rw [e2] at m2
  nlinarith

/-- y log y ≥ −e⁻¹。 -/
theorem neg_inv_exp_le_mul_log {y : ℝ} (hy : 0 ≤ y) :
    -Real.exp (-1) ≤ y * Real.log y := by
  rcases hy.eq_or_lt with e | hy'
  · subst e; simp; exact (Real.exp_pos _).le
  have hc : 0 < Real.exp (-1) * y⁻¹ := mul_pos (Real.exp_pos _) (inv_pos.mpr hy')
  have l := Real.log_le_sub_one_of_pos hc
  rw [Real.log_mul (Real.exp_pos _).ne' (inv_pos.mpr hy').ne', Real.log_exp,
    Real.log_inv] at l
  have m := mul_le_mul_of_nonneg_left l hy'.le
  have e : y * (Real.exp (-1) * y⁻¹ - 1) = Real.exp (-1) - y := by
    field_simp
  rw [e] at m
  nlinarith

/-- 1 < a, 0 ≤ y のとき (y − min y a) log a ≤ y log y + e⁻¹。 -/
theorem trunc_pointwise {a y : ℝ} (ha : 1 < a) (hy : 0 ≤ y) :
    (y - min y a) * Real.log a ≤ y * Real.log y + Real.exp (-1) := by
  have hla : 0 ≤ Real.log a := Real.log_nonneg ha.le
  rcases le_or_lt y a with h | h
  · rw [min_eq_left h, sub_self, zero_mul]
    linarith [neg_inv_exp_le_mul_log hy]
  · rw [min_eq_right h.le]
    have hy' : 0 < y := by linarith
    have k1 : (y - a) * Real.log a ≤ y * Real.log a :=
      mul_le_mul_of_nonneg_right (by linarith) hla
    have k2 : y * Real.log a ≤ y * Real.log y :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) h.le) hy'.le
    linarith [(Real.exp_pos (-1)).le]

/-- Young 型: 0 ≤ y なら y V ≤ y log y − y + exp V。 -/
theorem mul_le_mul_log_add_exp {y : ℝ} (hy : 0 ≤ y) (V : ℝ) :
    y * V ≤ y * Real.log y - y + Real.exp V := by
  rcases hy.eq_or_lt with e | hy'
  · subst e; simp; exact (Real.exp_pos _).le
  have hc : 0 < Real.exp V / y := div_pos (Real.exp_pos _) hy'
  have l := Real.log_le_sub_one_of_pos hc
  rw [Real.log_div (Real.exp_pos _).ne' hy'.ne', Real.log_exp] at l
  have m := mul_le_mul_of_nonneg_left l hy'.le
  have e : y * (Real.exp V / y - 1) = Real.exp V - y := by field_simp
  rw [e] at m
  nlinarith

/-! ### 有限法則での補題 -/

section
variable {α : Type*} [Fintype α]

theorem E_add (μ f g : α → ℝ) : E μ (fun x => f x + g x) = E μ f + E μ g := by
  unfold E; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by ring

theorem E_mono {μ f g : α → ℝ} (hμ : ∀ x, 0 ≤ μ x) (h : ∀ x, f x ≤ g x) :
    E μ f ≤ E μ g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hμ x)

theorem E_nonneg {μ f : α → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hf : ∀ x, 0 ≤ f x) : 0 ≤ E μ f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (hf x)

/-- 二分割の損失: 非負重み μ、非負の h, g について
Ent h + Ent g ≤ Ent (h + g) + E (h + g) · log 2。 -/
theorem Ent_split_le {μ h g : α → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (hh : ∀ x, 0 ≤ h x) (hg : ∀ x, 0 ≤ g x) :
    Ent μ h + Ent μ g ≤
      Ent μ (fun x => h x + g x) + E μ (fun x => h x + g x) * Real.log 2 := by
  have p : E μ (fun x => h x * Real.log (h x)) + E μ (fun x => g x * Real.log (g x))
      ≤ E μ (fun x => (h x + g x) * Real.log (h x + g x)) := by
    rw [← E_add]; exact E_mono hμ fun x => mul_log_add_le (hh x) (hg x)
  have q := mass_split_le (E_nonneg hμ hh) (E_nonneg hμ hg)
  unfold Ent; rw [E_add μ h g] at *
  linarith

/-- 0 ≤ g ≤ u の形: Ent g + Ent (u − g) ≤ Ent u + E u · log 2。 -/
theorem Ent_split_sub_le {μ u g : α → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (hg : ∀ x, 0 ≤ g x) (hgu : ∀ x, g x ≤ u x) :
    Ent μ g + Ent μ (fun x => u x - g x) ≤ Ent μ u + E μ u * Real.log 2 := by
  have := Ent_split_le hμ hg (fun x => sub_nonneg.mpr (hgu x)) (h := g) (g := fun x => u x - g x)
  simpa using this

/-- 密度切断で捨てる質量（φ の期待値版）: 確率 μ、f ≥ 0、1 < a のとき
E (f − min f a) · log a ≤ E (f log f) + e⁻¹。 -/
theorem trunc_mass_mul_log_le {μ f : α → ℝ} (hμ : Prob μ) (hf : ∀ x, 0 ≤ f x)
    {a : ℝ} (ha : 1 < a) :
    E μ (fun x => f x - min (f x) a) * Real.log a ≤
      E μ (fun x => f x * Real.log (f x)) + Real.exp (-1) := by
  have h1 : E μ (fun x => f x - min (f x) a) * Real.log a =
      E μ (fun x => (f x - min (f x) a) * Real.log a) := by
    unfold E; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
  have h2 : E μ (fun x => f x * Real.log (f x) + Real.exp (-1)) =
      E μ (fun x => f x * Real.log (f x)) + Real.exp (-1) := by
    rw [E_add]; congr 1; unfold E; rw [← Finset.sum_mul, hμ.2, one_mul]
  rw [h1, ← h2]
  exact E_mono hμ.1 fun x => trunc_pointwise ha (hf x)

/-- 密度切断で捨てる質量: Density μ f（確率 μ）、1 < a のとき
E (f − min f a) ≤ (Ent f + e⁻¹) / log a。 -/
theorem trunc_mass_le {μ f : α → ℝ} (hμ : Prob μ) (hf : Density μ f)
    {a : ℝ} (ha : 1 < a) :
    E μ (fun x => f x - min (f x) a) ≤ (Ent μ f + Real.exp (-1)) / Real.log a := by
  have hla : 0 < Real.log a := Real.log_pos ha
  have k := trunc_mass_mul_log_le hμ hf.1 ha
  have e : Ent μ f = E μ (fun x => f x * Real.log (f x)) := by
    unfold Ent; rw [hf.2]; simp
  rw [le_div_iff₀ hla, e]; exact k

/-- 捨てる質量は非負。 -/
theorem trunc_mass_nonneg {μ f : α → ℝ} (hμ : ∀ x, 0 ≤ μ x) (a : ℝ) :
    0 ≤ E μ (fun x => f x - min (f x) a) :=
  E_nonneg hμ fun _ => sub_nonneg.mpr (min_le_left _ _)

/-- 指数傾斜（Gibbs 変分不等式）: 確率 μ、f ≥ 0、任意の V について
E (f V) ≤ Ent f + E f · log E (exp V)。 -/
theorem E_mul_le_Ent_add_log {μ f : α → ℝ} (hμ : Prob μ) (hf : ∀ x, 0 ≤ f x)
    (V : α → ℝ) :
    E μ (fun x => f x * V x) ≤
      Ent μ f + E μ f * Real.log (E μ (fun x => Real.exp (V x))) := by
  set G := E μ (fun x => Real.exp (V x)) with hGdef
  set m := E μ f with hmdef
  have hG : 0 < G := by
    obtain ⟨y, hy⟩ : ∃ y, 0 < μ y := by
      by_contra hc; push_neg at hc
      have : ∑ x, μ x ≤ 0 := Finset.sum_nonpos fun x _ => hc x
      linarith [hμ.2]
    have : μ y * Real.exp (V y) ≤ G :=
      Finset.single_le_sum (f := fun x => μ x * Real.exp (V x))
        (fun x _ => mul_nonneg (hμ.1 x) (Real.exp_pos _).le) (Finset.mem_univ y)
    linarith [mul_pos hy (Real.exp_pos (V y))]
  rcases (E_nonneg hμ.1 hf).eq_or_lt with hm0 | hm
  · -- m = 0: 台上で f = 0
    have z : ∀ x, μ x * f x = 0 := by
      have hs : ∑ x, μ x * f x = 0 := by
        have h := hm0.symm; unfold E at h; exact h
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun x _ => mul_nonneg (hμ.1 x) (hf x))).mp hs
      exact fun x => this x (Finset.mem_univ x)
    have a1 : E μ (fun x => f x * V x) = 0 := by
      unfold E; exact Finset.sum_eq_zero fun x _ => by rw [← mul_assoc, z x, zero_mul]
    have a2 : E μ (fun x => f x * Real.log (f x)) = 0 := by
      unfold E; exact Finset.sum_eq_zero fun x _ => by rw [← mul_assoc, z x, zero_mul]
    have hm' : m = 0 := by rw [hmdef]; exact hm0.symm
    unfold Ent; rw [a1, a2, ← hmdef, hm']; simp
  · -- m > 0: 各点で V' = V − log G + log m に Young を適用
    have pt : ∀ x, f x * (V x - Real.log G + Real.log m) ≤
        f x * Real.log (f x) - f x + Real.exp (V x) * (m / G) := by
      intro x
      have k := mul_le_mul_log_add_exp (hf x) (V x - Real.log G + Real.log m)
      have e : Real.exp (V x - Real.log G + Real.log m) = Real.exp (V x) * (m / G) := by
        rw [Real.exp_add, Real.exp_sub, Real.exp_log hG, Real.exp_log hm]; ring
      rwa [e] at k
    have s := E_mono hμ.1 pt
    have lhs : E μ (fun x => f x * (V x - Real.log G + Real.log m)) =
        E μ (fun x => f x * V x) - m * Real.log G + m * Real.log m := by
      unfold E
      have : ∀ x, μ x * (f x * (V x - Real.log G + Real.log m)) =
          μ x * (f x * V x) - (μ x * f x) * Real.log G + (μ x * f x) * Real.log m :=
        fun x => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rfl
    have rhs : E μ (fun x => f x * Real.log (f x) - f x + Real.exp (V x) * (m / G)) =
        E μ (fun x => f x * Real.log (f x)) - m + G * (m / G) := by
      unfold E
      have : ∀ x, μ x * (f x * Real.log (f x) - f x + Real.exp (V x) * (m / G)) =
          μ x * (f x * Real.log (f x)) - μ x * f x + (μ x * Real.exp (V x)) * (m / G) :=
        fun x => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rfl
    rw [lhs, rhs] at s
    have e : G * (m / G) = m := by field_simp
    rw [e] at s
    unfold Ent; rw [← hmdef]
    linarith

/-- 指数傾斜の密度版: Density μ f なら E (f V) ≤ Ent f + log E (exp V)。 -/
theorem E_mul_le_Ent_add_log_density {μ f : α → ℝ} (hμ : Prob μ) (hf : Density μ f)
    (V : α → ℝ) :
    E μ (fun x => f x * V x) ≤ Ent μ f + Real.log (E μ (fun x => Real.exp (V x))) := by
  have := E_mul_le_Ent_add_log hμ hf.1 V
  rwa [hf.2, one_mul] at this

end

end DG.F3
