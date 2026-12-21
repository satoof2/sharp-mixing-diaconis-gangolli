import DG.Core
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen

noncomputable section
open scoped BigOperators
namespace DG.F1
open DG

/-- ψ_a(y) = y log y − y log a − y + a. -/
def psi (a y : ℝ) : ℝ := y * Real.log y - y * Real.log a - y + a

theorem psi_nonneg {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) : 0 ≤ psi a y := by
  unfold psi
  rcases hy.eq_or_lt with h | h
  · subst h; simp; exact ha.le
  · have h1 : Real.log (a / y) ≤ a / y - 1 := Real.log_le_sub_one_of_pos (div_pos ha h)
    rw [Real.log_div ha.ne' h.ne'] at h1
    have h2 : y * (Real.log a - Real.log y) ≤ y * (a / y - 1) :=
      mul_le_mul_of_nonneg_left h1 h.le
    have h3 : y * (a / y - 1) = a - y := by field_simp
    nlinarith

theorem psi_self (a : ℝ) : psi a a = 0 := by unfold psi; ring

section
variable {α : Type*} [Fintype α]

/-- ψ の展開: E_μ ψ_a(f) = Ent_μ f + ψ_a(E_μ f)（Σμ = 1）。 -/
theorem E_psi (μ f : α → ℝ) (hμ : ∑ x, μ x = 1) (a : ℝ) :
    E μ (fun x => psi a (f x)) = Ent μ f + psi a (E μ f) := by
  unfold Ent E psi
  have h1 : ∑ x, μ x * (f x * Real.log (f x) - f x * Real.log a - f x + a) =
      ∑ x, μ x * (f x * Real.log (f x)) - (∑ x, μ x * f x) * Real.log a
        - ∑ x, μ x * f x + a * ∑ x, μ x := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [h1, hμ]; ring

theorem E_nonneg {μ f : α → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hf : ∀ x, 0 ≤ f x) : 0 ≤ E μ f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (hf x)

theorem Ent_eq_zero_of_mul_eq_zero {μ f : α → ℝ} (h : ∀ x, μ x * f x = 0) :
    Ent μ f = 0 := by
  unfold Ent E
  have h1 : ∑ x, μ x * f x = 0 := Finset.sum_eq_zero fun x _ => h x
  have h2 : ∑ x, μ x * (f x * Real.log (f x)) = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [← mul_assoc, h x, zero_mul]
  rw [h1, h2]; simp

theorem mul_eq_zero_of_E_eq_zero {μ f : α → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hf : ∀ x, 0 ≤ f x)
    (h : E μ f = 0) (x : α) : μ x * f x = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => mul_nonneg (hμ y) (hf y))).1 h x
    (Finset.mem_univ x)

theorem Ent_nonneg {μ f : α → ℝ} (hμ : Prob μ) (hf : ∀ x, 0 ≤ f x) : 0 ≤ Ent μ f := by
  rcases (E_nonneg hμ.1 hf).eq_or_lt with h | h
  · rw [Ent_eq_zero_of_mul_eq_zero (mul_eq_zero_of_E_eq_zero hμ.1 hf h.symm)]
  · have h1 := E_psi μ f hμ.2 (E μ f)
    rw [psi_self, add_zero] at h1
    rw [← h1]
    exact E_nonneg hμ.1 fun x => psi_nonneg h (hf x)

theorem mul_log_mul (c y : ℝ) :
    (c * y) * Real.log (c * y) = c * y * Real.log c + c * (y * Real.log y) := by
  by_cases hc : c = 0
  · simp [hc]
  by_cases hy : y = 0
  · simp [hy]
  rw [Real.log_mul hc hy]; ring

/-- 斉次性（任意の実数 c）。 -/
theorem Ent_const_mul (μ f : α → ℝ) (c : ℝ) :
    Ent μ (fun x => c * f x) = c * Ent μ f := by
  unfold Ent E
  simp_rw [mul_log_mul]
  have h1 : ∑ x, μ x * (c * f x) = c * ∑ x, μ x * f x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  have h2 : ∑ x, μ x * (c * f x * Real.log c + c * (f x * Real.log (f x))) =
      c * Real.log c * ∑ x, μ x * f x + c * ∑ x, μ x * (f x * Real.log (f x)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1, h2, mul_log_mul]; ring

/-- 法則支配: v ≤ C w なら Ent_v g ≤ C Ent_w g。 -/
theorem Ent_le_of_law_le {v w g : α → ℝ} {C : ℝ} (hv : Prob v) (hw : Prob w)
    (hg : ∀ x, 0 ≤ g x) (hvw : ∀ x, v x ≤ C * w x) : Ent v g ≤ C * Ent w g := by
  rcases (E_nonneg hw.1 hg).eq_or_lt with h | h
  · have hw0 := mul_eq_zero_of_E_eq_zero hw.1 hg h.symm
    have hv0 : ∀ x, v x * g x = 0 := by
      intro x
      rcases mul_eq_zero.1 (hw0 x) with h0 | h0
      · have : v x = 0 := le_antisymm (by simpa [h0] using hvw x) (hv.1 x)
        simp [this]
      · simp [h0]
    rw [Ent_eq_zero_of_mul_eq_zero hv0, Ent_eq_zero_of_mul_eq_zero hw0, mul_zero]
  · set a := E w g
    have hψ : ∀ x, 0 ≤ psi a (g x) := fun x => psi_nonneg h (hg x)
    have hv1 := E_psi v g hv.2 a
    have hw1 := E_psi w g hw.2 a
    rw [psi_self, add_zero] at hw1
    have h2 : 0 ≤ psi a (E v g) := psi_nonneg h (E_nonneg hv.1 hg)
    have h3 : E v (fun x => psi a (g x)) ≤ C * E w (fun x => psi a (g x)) := by
      unfold E
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hvw x) (hψ x)
    rw [← hw1]
    linarith

/-- 法則凹性: Σ pᵢ Ent_{vᵢ} g ≤ Ent_{Σ pᵢ vᵢ} g。 -/
theorem Ent_law_concave {ι : Type*} [Fintype ι] {p : ι → ℝ} {vs : ι → α → ℝ}
    {g : α → ℝ} (hp : Prob p) (hvs : ∀ i x, 0 ≤ vs i x) (hg : ∀ x, 0 ≤ g x) :
    ∑ i, p i * Ent (vs i) g ≤ Ent (fun x => ∑ i, p i * vs i x) g := by
  set m : ι → ℝ := fun i => E (vs i) g
  have hE : ∀ h : α → ℝ, E (fun x => ∑ i, p i * vs i x) h = ∑ i, p i * E (vs i) h := by
    intro h
    unfold E
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
  have hJ := Real.convexOn_mul_log.map_sum_le (t := Finset.univ) (w := p) (p := m)
    (fun i _ => hp.1 i) hp.2 (fun i _ => Set.mem_Ici.2 (E_nonneg (hvs i) hg))
  simp only [smul_eq_mul] at hJ
  have hL : ∑ i, p i * Ent (vs i) g =
      ∑ i, p i * E (vs i) (fun x => g x * Real.log (g x)) - ∑ i, p i * (m i * Real.log (m i)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Ent, m]; ring
  rw [hL]
  unfold Ent
  rw [hE, hE]
  linarith
end

end DG.F1
