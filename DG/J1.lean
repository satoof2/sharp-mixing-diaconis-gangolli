import DG.F1

noncomputable section
open scoped BigOperators
namespace DG.J1
open DG

section
variable {α : Type*} [Fintype α]

/-- 重み付き法則 v w / E_v w。 -/
def tilt (v w : α → ℝ) (x : α) : ℝ := v x * w x / E v w

/-- w ≠ 1 の指示関数。 -/
def ind (w : α → ℝ) (x : α) : ℝ := if w x = 1 then 0 else 1

omit [Fintype α] in
theorem ind_nonneg (w : α → ℝ) (x : α) : 0 ≤ ind w x := by
  unfold ind; split_ifs <;> norm_num

theorem E_tilt (v w g : α → ℝ) : E (tilt v w) g = E v (fun x => w x * g x) / E v w := by
  simp only [E, tilt, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem tilt_prob {v w : α → ℝ} (hv : Prob v) (hw : ∀ x, 0 < v x → 0 ≤ w x)
    (hd : 0 < E v w) : Prob (tilt v w) := by
  refine ⟨fun x => ?_, ?_⟩
  · unfold tilt
    rcases (hv.1 x).eq_or_lt with h | h
    · rw [← h]; simp
    · exact div_nonneg (mul_nonneg h.le (hw x h)) hd.le
  · have h1 : ∑ x, tilt v w x = E v w * (E v w)⁻¹ := by
      simp only [E, tilt, div_eq_mul_inv, Finset.sum_mul]
    rw [h1]; exact mul_inv_cancel₀ hd.ne'

/-- 局所 Ent の分解:
Ent_v(wf) = d Ent_{vw/d} f + E_v[wf(log w − log d)]（d = E_v w ≠ 0）。 -/
theorem Ent_mul_decomp (v w f : α → ℝ) (hd : E v w ≠ 0) :
    Ent v (fun x => w x * f x) =
      E v w * Ent (tilt v w) f +
        E v (fun x => w x * f x * (Real.log (w x) - Real.log (E v w))) := by
  set d := E v w with hd_def
  set m := E v (fun x => w x * f x) with hm_def
  have hA : E v (fun x => w x * f x * Real.log (w x * f x)) =
      E v (fun x => w x * f x * Real.log (w x)) +
        E v (fun x => w x * (f x * Real.log (f x))) := by
    simp only [E]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [F1.mul_log_mul]; ring
  have hB : E (tilt v w) (fun x => f x * Real.log (f x)) =
      E v (fun x => w x * (f x * Real.log (f x))) / d := E_tilt v w _
  have hC : E (tilt v w) f = m / d := E_tilt v w f
  have hE : E v (fun x => w x * f x * (Real.log (w x) - Real.log d)) =
      E v (fun x => w x * f x * Real.log (w x)) - m * Real.log d := by
    simp only [hm_def, E]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hL : m * Real.log (m / d) = m * Real.log m - m * Real.log d := by
    by_cases hm : m = 0
    · simp [hm]
    · rw [Real.log_div hm hd]; ring
  have hlhs : Ent v (fun x => w x * f x) =
      E v (fun x => w x * f x * Real.log (w x * f x)) - m * Real.log m := rfl
  rw [hlhs, hA, hE]
  unfold Ent
  rw [hB, hC, mul_sub, mul_div_cancel₀ _ hd, ← mul_assoc, mul_div_cancel₀ _ hd, hL]
  ring

/-- 第1項の法則支配: v w ≤ K μ なら d Ent_{vw/d} f ≤ K Ent_μ f。 -/
theorem tilt_Ent_le {v w f μ : α → ℝ} {K : ℝ} (hv : Prob v) (hμ : Prob μ)
    (hw : ∀ x, 0 < v x → 0 ≤ w x) (hd : 0 < E v w) (hf : ∀ x, 0 ≤ f x)
    (hvw : ∀ x, v x * w x ≤ K * μ x) :
    E v w * Ent (tilt v w) f ≤ K * Ent μ f := by
  have h1 : ∀ x, tilt v w x ≤ (K / E v w) * μ x := by
    intro x
    unfold tilt
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hvw x) hd.le
  have h2 := F1.Ent_le_of_law_le (tilt_prob hv hw hd) hμ hf h1
  have h3 := mul_le_mul_of_nonneg_left h2 hd.le
  rwa [← mul_assoc, mul_div_cancel₀ _ hd.ne'] at h3

/-- 台上の上界 w ≤ D² と v ≤ C μ から v w ≤ D² C μ。 -/
theorem mul_le_of_support {v w μ : α → ℝ} {D C : ℝ} (hv : Prob v) (hC : 0 ≤ C)
    (hw : ∀ x, 0 < v x → w x ≤ D ^ 2) (hvμ : ∀ x, v x ≤ C * μ x) (hμ : ∀ x, 0 ≤ μ x) (x : α) :
    v x * w x ≤ D ^ 2 * C * μ x := by
  rcases (hv.1 x).eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact mul_nonneg (mul_nonneg (sq_nonneg D) hC) (hμ x)
  · calc v x * w x ≤ v x * D ^ 2 := mul_le_mul_of_nonneg_left (hw x h) h.le
      _ ≤ C * μ x * D ^ 2 := mul_le_mul_of_nonneg_right (hvμ x) (sq_nonneg D)
      _ = D ^ 2 * C * μ x := by ring

/-- t ≥ D⁻² での対数の評価: |log t| ≤ D² |t − 1|。 -/
theorem abs_log_le {D t : ℝ} (hD : 1 ≤ D) (h1 : (D ^ 2)⁻¹ ≤ t) :
    |Real.log t| ≤ D ^ 2 * |t - 1| := by
  have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD
  have ht : 0 < t := lt_of_lt_of_le (inv_pos.2 (by linarith)) h1
  rcases le_or_lt 1 t with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h), abs_of_nonneg (by linarith)]
    have := Real.log_le_sub_one_of_pos ht
    nlinarith
  · rw [abs_of_neg (Real.log_neg ht h), abs_of_neg (by linarith)]
    have h3 := Real.log_le_sub_one_of_pos (inv_pos.2 ht)
    rw [Real.log_inv] at h3
    have h4 : t⁻¹ - 1 = (1 - t) * t⁻¹ := by field_simp
    have h5 : t⁻¹ ≤ D ^ 2 := by
      have := inv_anti₀ (inv_pos.2 (by linarith)) h1
      rwa [inv_inv] at this
    have h6 : (1 - t) * t⁻¹ ≤ (1 - t) * D ^ 2 := mul_le_mul_of_nonneg_left h5 (by linarith)
    nlinarith

theorem abs_sub_one_le {D t : ℝ} (hD : 1 ≤ D) (h0 : 0 ≤ t) (h2 : t ≤ D ^ 2) :
    |t - 1| ≤ D ^ 2 := by
  have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD
  rw [abs_le]; constructor <;> linarith

omit [Fintype α] in
/-- |t − 1| ≤ D² · 1[t ≠ 1]。 -/
theorem abs_sub_one_le_ind {D : ℝ} {w : α → ℝ} (hD : 1 ≤ D) {x : α} (h0 : 0 ≤ w x)
    (h2 : w x ≤ D ^ 2) : |w x - 1| ≤ D ^ 2 * ind w x := by
  unfold ind
  split_ifs with h
  · rw [h]; simp
  · rw [mul_one]; exact abs_sub_one_le hD h0 h2

omit [Fintype α] in
theorem abs_log_le_ind {D : ℝ} {w : α → ℝ} (hD : 1 ≤ D) {x : α} (h1 : (D ^ 2)⁻¹ ≤ w x)
    (h2 : w x ≤ D ^ 2) : |Real.log (w x)| ≤ D ^ 4 * ind w x := by
  have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
  have h0 : 0 ≤ w x := le_trans (inv_nonneg.2 hD2) h1
  calc |Real.log (w x)| ≤ D ^ 2 * |w x - 1| := abs_log_le hD h1
    _ ≤ D ^ 2 * (D ^ 2 * ind w x) :=
        mul_le_mul_of_nonneg_left (abs_sub_one_le_ind hD h0 h2) hD2
    _ = D ^ 4 * ind w x := by ring

/-- 台上で D⁻² ≤ w ≤ D² なら d = E_v w も同区間。 -/
theorem E_bounds {v w : α → ℝ} {D : ℝ} (hv : Prob v)
    (hw : ∀ x, 0 < v x → (D ^ 2)⁻¹ ≤ w x ∧ w x ≤ D ^ 2) :
    (D ^ 2)⁻¹ ≤ E v w ∧ E v w ≤ D ^ 2 := by
  have key : ∀ x, v x * (D ^ 2)⁻¹ ≤ v x * w x ∧ v x * w x ≤ v x * D ^ 2 := by
    intro x
    rcases (hv.1 x).eq_or_lt with h | h
    · rw [← h]; simp
    · exact ⟨mul_le_mul_of_nonneg_left (hw x h).1 h.le,
        mul_le_mul_of_nonneg_left (hw x h).2 h.le⟩
  have hs : ∀ c : ℝ, ∑ x, v x * c = c := fun c => by rw [← Finset.sum_mul, hv.2, one_mul]
  constructor
  · unfold E; rw [← hs (D ^ 2)⁻¹]; exact Finset.sum_le_sum fun x _ => (key x).1
  · unfold E; rw [← hs (D ^ 2)]; exact Finset.sum_le_sum fun x _ => (key x).2

theorem E_pos {v w : α → ℝ} {D : ℝ} (hD : 1 ≤ D) (hv : Prob v)
    (hw : ∀ x, 0 < v x → (D ^ 2)⁻¹ ≤ w x ∧ w x ≤ D ^ 2) : 0 < E v w :=
  lt_of_lt_of_le (inv_pos.2 (by nlinarith)) (E_bounds hv hw).1

/-- |d − 1| ≤ D² v(A)。 -/
theorem abs_E_sub_one_le {v w : α → ℝ} {D : ℝ} (hD : 1 ≤ D) (hv : Prob v)
    (hw : ∀ x, 0 < v x → (D ^ 2)⁻¹ ≤ w x ∧ w x ≤ D ^ 2) :
    |E v w - 1| ≤ D ^ 2 * E v (ind w) := by
  have h1 : E v w - 1 = ∑ x, v x * (w x - 1) := by
    simp only [E, mul_sub, mul_one, Finset.sum_sub_distrib, hv.2]
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold E
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [abs_mul, abs_of_nonneg (hv.1 x)]
  rcases (hv.1 x).eq_or_lt with h | h
  · rw [← h]; simp
  · have h0 : 0 ≤ w x := le_trans (inv_nonneg.2 (sq_nonneg D)) (hw x h).1
    have := mul_le_mul_of_nonneg_left (abs_sub_one_le_ind hD h0 (hw x h).2) h.le
    linarith [this]

/-- |log d| ≤ D⁴ v(A)。 -/
theorem abs_log_E_le {v w : α → ℝ} {D : ℝ} (hD : 1 ≤ D) (hv : Prob v)
    (hw : ∀ x, 0 < v x → (D ^ 2)⁻¹ ≤ w x ∧ w x ≤ D ^ 2) :
    |Real.log (E v w)| ≤ D ^ 4 * E v (ind w) := by
  have hb := E_bounds hv hw
  calc |Real.log (E v w)| ≤ D ^ 2 * |E v w - 1| := abs_log_le hD hb.1
    _ ≤ D ^ 2 * (D ^ 2 * E v (ind w)) :=
        mul_le_mul_of_nonneg_left (abs_E_sub_one_le hD hv hw) (sq_nonneg D)
    _ = D ^ 4 * E v (ind w) := by ring

/-- 誤差項の評価:
|E_v[wf(log w − log d)]| ≤ D⁴ (E_v[wf 1_A] + E_v(wf) v(A))、A = {w ≠ 1}。 -/
theorem abs_err_le {v w f : α → ℝ} {D : ℝ} (hD : 1 ≤ D) (hv : Prob v)
    (hw : ∀ x, 0 < v x → (D ^ 2)⁻¹ ≤ w x ∧ w x ≤ D ^ 2) (hf : ∀ x, 0 ≤ f x) :
    |E v (fun x => w x * f x * (Real.log (w x) - Real.log (E v w)))| ≤
      D ^ 4 * (E v (fun x => w x * f x * ind w x) +
        E v (fun x => w x * f x) * E v (ind w)) := by
  have hd := abs_log_E_le hD hv hw
  set e := E v (ind w)
  have hrhs : D ^ 4 * (E v (fun x => w x * f x * ind w x) + E v (fun x => w x * f x) * e) =
      ∑ x, v x * (w x * f x * (D ^ 4 * ind w x + D ^ 4 * e)) := by
    unfold E
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hrhs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rcases (hv.1 x).eq_or_lt with h | h
  · rw [← h]; simp
  · have h0 : 0 ≤ w x := le_trans (inv_nonneg.2 (sq_nonneg D)) (hw x h).1
    have hwf : 0 ≤ v x * (w x * f x) := mul_nonneg h.le (mul_nonneg h0 (hf x))
    have hl : |Real.log (w x) - Real.log (E v w)| ≤ D ^ 4 * ind w x + D ^ 4 * e :=
      (abs_sub _ _).trans (add_le_add (abs_log_le_ind hD (hw x h).1 (hw x h).2) hd)
    show |v x * (w x * f x * (Real.log (w x) - Real.log (E v w)))| ≤ _
    rw [show v x * (w x * f x * (Real.log (w x) - Real.log (E v w))) =
        (v x * (w x * f x)) * (Real.log (w x) - Real.log (E v w)) by ring,
      abs_mul, abs_of_nonneg hwf]
    calc v x * (w x * f x) * |Real.log (w x) - Real.log (E v w)|
        ≤ v x * (w x * f x) * (D ^ 4 * ind w x + D ^ 4 * e) :=
          mul_le_mul_of_nonneg_left hl hwf
      _ = v x * (w x * f x * (D ^ 4 * ind w x + D ^ 4 * e)) := by ring

/-- 分解と誤差評価をまとめた上界（第1項は分解のまま残す）。 -/
theorem Ent_mul_le_tilt {v w f : α → ℝ} {D : ℝ} (hD : 1 ≤ D) (hv : Prob v)
    (hw : ∀ x, 0 < v x → (D ^ 2)⁻¹ ≤ w x ∧ w x ≤ D ^ 2) (hf : ∀ x, 0 ≤ f x) :
    Ent v (fun x => w x * f x) ≤
      E v w * Ent (tilt v w) f +
        D ^ 4 * (E v (fun x => w x * f x * ind w x) +
          E v (fun x => w x * f x) * E v (ind w)) := by
  rw [Ent_mul_decomp v w f (E_pos hD hv hw).ne']
  have := abs_err_le hD hv hw hf
  linarith [le_abs_self (E v (fun x => w x * f x * (Real.log (w x) - Real.log (E v w))))]

/-- 同じ型の上で v ≤ C μ のときの局所 Ent の評価。 -/
theorem Ent_mul_le {v w f μ : α → ℝ} {D C : ℝ} (hD : 1 ≤ D) (hC : 0 ≤ C) (hv : Prob v)
    (hμ : Prob μ) (hw : ∀ x, 0 < v x → (D ^ 2)⁻¹ ≤ w x ∧ w x ≤ D ^ 2)
    (hf : ∀ x, 0 ≤ f x) (hvμ : ∀ x, v x ≤ C * μ x) :
    Ent v (fun x => w x * f x) ≤
      D ^ 2 * C * Ent μ f +
        D ^ 4 * (E v (fun x => w x * f x * ind w x) +
          E v (fun x => w x * f x) * E v (ind w)) := by
  have h1 := Ent_mul_le_tilt hD hv hw hf
  have hw0 : ∀ x, 0 < v x → 0 ≤ w x :=
    fun x h => le_trans (inv_nonneg.2 (sq_nonneg D)) (hw x h).1
  have h2 := tilt_Ent_le hv hμ hw0 (E_pos hD hv hw) hf
    (mul_le_of_support hv hC (fun x h => (hw x h).2) hvμ hμ.1)
  linarith

end

end DG.J1
