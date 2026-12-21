import DG.P1
import DG.B3
import DG.D1

noncomputable section
open scoped BigOperators
namespace DG.P2
open DG

variable {D : ℕ} {B : Margins D}

/-- セル e が y → z で減る。 -/
def dec (e : Fin B.I × Fin B.J) (y z : Ω B) : Prop := cell z e.1 e.2 < cell y e.1 e.2

instance (e : Fin B.I × Fin B.J) (y z : Ω B) : Decidable (dec e y z) := by
  unfold dec; infer_instance

/-- y からセル e を減らす確率 a_e(y)。 -/
def aDec (F : ℝ) (e : Fin B.I × Fin B.J) (y : Ω B) : ℝ :=
  ∑ z, if dec e y z then KF B F y z else 0

/-- 二セル e,f を同時に減らす確率。 -/
def aDec2 (F : ℝ) (e f : Fin B.I × Fin B.J) (y : Ω B) : ℝ :=
  ∑ z, if dec e y z ∧ dec f y z then KF B F y z else 0

/-- セル別の無印重み w_e(y,z)。 -/
def wt (F : ℝ) (e : Fin B.I × Fin B.J) (y z : Ω B) : ℝ :=
  if dec e y z then 0 else (1 - q B F) / (1 - aDec F e y)

/-- 二点更新の実数部分。 -/
theorem pair_alg {qq ae af d F : ℝ} (hae0 : 0 ≤ ae) (hqe : ae ≤ qq) (haf0 : 0 ≤ af)
    (hqf : af ≤ qq) (hq : qq ≤ 1 / 4) (hd0 : 0 ≤ d) (hde : d ≤ ae)
    (hd1 : d ≤ 1 / F) :
    (1 - qq) / (1 - ae) * ((1 - qq) / (1 - af)) * (1 - ae - af + d) ≤
      1 - 2 * qq + 1 / F + 3 * qq ^ 2 := by
  have hae : 0 < 1 - ae := by linarith
  have haf : 0 < 1 - af := by linarith
  obtain ⟨re, hre⟩ : ∃ re, re = (qq - ae) / (1 - ae) := ⟨_, rfl⟩
  obtain ⟨rf, hrf⟩ : ∃ rf, rf = (qq - af) / (1 - af) := ⟨_, rfl⟩
  have hce : (1 - qq) / (1 - ae) = 1 - re := by rw [hre]; field_simp
  have hcf : (1 - qq) / (1 - af) = 1 - rf := by rw [hrf]; field_simp
  have hme : ae + (1 - ae) * re = qq := by rw [hre]; field_simp
  have hmf : af + (1 - af) * rf = qq := by rw [hrf]; field_simp
  have hre0 : 0 ≤ re := by rw [hre]; exact div_nonneg (by linarith) hae.le
  have hrf0 : 0 ≤ rf := by rw [hrf]; exact div_nonneg (by linarith) haf.le
  have hreq : re ≤ qq := by rw [hre, div_le_iff₀ hae]; nlinarith
  have hrfq : rf ≤ qq := by rw [hrf, div_le_iff₀ haf]; nlinarith
  set X := 1 - ae - af + d
  set M := d + (ae - d) * rf + (af - d) * re + X * (re * rf)
  have hid : (1 - re) * (1 - rf) * X =
      1 - (ae + (1 - ae) * re) - (af + (1 - af) * rf) + M := by
    simp only [M, X]; ring
  rw [hce, hcf, hid, hme, hmf]
  have hX1 : X ≤ 1 := by simp only [X]; linarith
  have h1 : (ae - d) * rf ≤ qq * qq :=
    mul_le_mul (by linarith) hrfq hrf0 (by linarith)
  have h2 : (af - d) * re ≤ qq * qq :=
    mul_le_mul (by linarith) hreq hre0 (by linarith)
  have h3 : X * (re * rf) ≤ 1 * (qq * qq) :=
    mul_le_mul hX1 (mul_le_mul hreq hrfq hrf0 (by linarith)) (mul_nonneg hre0 hrf0)
      zero_le_one
  have : M ≤ 1 / F + 3 * qq ^ 2 := by simp only [M]; nlinarith
  linarith

section
variable {F : ℝ} (hF : 0 < F) (hN : n B ^ 2 ≤ F) (hq : q B F ≤ 1 / 4)
include hF hN

theorem KF_nonneg (y z : Ω B) : 0 ≤ KF B F y z := (B3.KF_markov hF hN y).1 z

theorem aDec_nonneg (e : Fin B.I × Fin B.J) (y : Ω B) : 0 ≤ aDec F e y :=
  Finset.sum_nonneg fun z _ => by
    split_ifs
    · exact KF_nonneg hF hN y z
    · exact le_refl 0

omit hN in
theorem aDec_le_q (e : Fin B.I × Fin B.J) (y : Ω B) : aDec F e y ≤ q B F :=
  B3.single_decrease_probability y e hF

theorem aDec2_nonneg (e f : Fin B.I × Fin B.J) (y : Ω B) : 0 ≤ aDec2 F e f y :=
  Finset.sum_nonneg fun z _ => by
    split_ifs
    · exact KF_nonneg hF hN y z
    · exact le_refl 0

omit hN in
theorem aDec2_le (e f : Fin B.I × Fin B.J) (hef : e ≠ f) (y : Ω B) :
    aDec2 F e f y ≤ 1 / F :=
  B3.double_decrease_probability y e f hef hF

theorem aDec2_le_left (e f : Fin B.I × Fin B.J) (y : Ω B) : aDec2 F e f y ≤ aDec F e y :=
  Finset.sum_le_sum fun z _ => by
    by_cases h1 : dec e y z
    · by_cases h2 : dec f y z <;> simp [h1, h2, KF_nonneg hF hN y z]
    · have : ¬ (dec e y z ∧ dec f y z) := fun h => h1 h.1
      simp [h1, this]

theorem aDec2_le_right (e f : Fin B.I × Fin B.J) (y : Ω B) :
    aDec2 F e f y ≤ aDec F f y :=
  Finset.sum_le_sum fun z _ => by
    by_cases h1 : dec f y z
    · by_cases h2 : dec e y z <;> simp [h1, h2, KF_nonneg hF hN y z]
    · have : ¬ (dec e y z ∧ dec f y z) := fun h => h1 h.2
      simp [h1, this]

include hq

omit hN in
theorem one_sub_aDec_pos (e : Fin B.I × Fin B.J) (y : Ω B) : 0 < 1 - aDec F e y := by
  have := aDec_le_q hF e y; linarith

omit hN in
theorem wt_nonneg (e : Fin B.I × Fin B.J) (y z : Ω B) : 0 ≤ wt F e y z := by
  unfold wt; split_ifs
  · exact le_refl 0
  · exact div_nonneg (by linarith) (one_sub_aDec_pos hF hq e y).le

omit hN in
theorem wt_le_one (e : Fin B.I × Fin B.J) (y z : Ω B) : wt F e y z ≤ 1 := by
  unfold wt; split_ifs
  · norm_num
  · rw [div_le_one (one_sub_aDec_pos hF hq e y)]
    linarith [aDec_le_q hF e y]

omit hF hN hq in
/-- 減らない遷移の確率は 1 − a_e(y)。 -/
theorem sum_not_dec (e : Fin B.I × Fin B.J) (y : Ω B) :
    (∑ z, if dec e y z then 0 else KF B F y z) = 1 - aDec F e y := by
  rw [← B3.KF_row_sum F y, aDec, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring

omit hN in
/-- 単独更新: Σ_z H(y,z) w_e(y,z) = 1 − q。 -/
theorem single_update (e : Fin B.I × Fin B.J) (y : Ω B) :
    ∑ z, KF B F y z * wt F e y z = 1 - q B F := by
  have h1 : ∀ z, KF B F y z * wt F e y z =
      (1 - q B F) / (1 - aDec F e y) * (if dec e y z then 0 else KF B F y z) := by
    intro z; unfold wt; split_ifs <;> ring
  simp_rw [h1]
  rw [← Finset.mul_sum, sum_not_dec e y]
  exact div_mul_cancel₀ _ (one_sub_aDec_pos hF hq e y).ne'

/-- 二点更新: e ≠ f なら Σ_z H(y,z) w_e w_f ≤ 1 − 2q + 1/F + 3q²。 -/
theorem pair_update (e f : Fin B.I × Fin B.J) (hef : e ≠ f) (y : Ω B) :
    ∑ z, KF B F y z * (wt F e y z * wt F f y z) ≤
      1 - 2 * q B F + 1 / F + 3 * q B F ^ 2 := by
  have hX : (∑ z, if dec e y z ∨ dec f y z then 0 else KF B F y z) =
      1 - aDec F e y - aDec F f y + aDec2 F e f y := by
    have h1 : (∑ z, if dec e y z ∨ dec f y z then 0 else KF B F y z) =
        ∑ z, (KF B F y z - (if dec e y z then KF B F y z else 0) -
        (if dec f y z then KF B F y z else 0) +
        (if dec e y z ∧ dec f y z then KF B F y z else 0)) :=
      Finset.sum_congr rfl fun z _ => by
        by_cases h1 : dec e y z <;> by_cases h2 : dec f y z <;> simp [h1, h2]
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      B3.KF_row_sum]
    rfl
  have hsum : ∑ z, KF B F y z * (wt F e y z * wt F f y z) =
      (1 - q B F) / (1 - aDec F e y) * ((1 - q B F) / (1 - aDec F f y)) *
        ∑ z, if dec e y z ∨ dec f y z then 0 else KF B F y z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold wt
    by_cases h1 : dec e y z <;> by_cases h2 : dec f y z <;> simp [h1, h2]
    ring
  rw [hsum]
  rw [hX]
  exact pair_alg (aDec_nonneg hF hN e y) (aDec_le_q hF e y) (aDec_nonneg hF hN f y)
    (aDec_le_q hF f y) hq (aDec2_nonneg hF hN e f y) (aDec2_le_left hF hN e f y)
    (aDec2_le hF e f hef y)

end

/-- 無印の遷移では正セルは正のまま。 -/
theorem step_pos (F : ℝ) (e : Fin B.I × Fin B.J) (y z : Ω B)
    (h : KF B F y z * wt F e y z ≠ 0) (hy : 0 < cell y e.1 e.2) : 0 < cell z e.1 e.2 := by
  by_cases hd : dec e y z
  · exact absurd (by simp [wt, hd]) h
  · unfold dec at hd; omega

/-- 台の包含: b_e(z) ≠ 0 なら（初期に正なセル e は）z でも正。 -/
theorem bArr_support (F : ℝ) (x : Ω B) (e : Fin B.I × Fin B.J) (hx : 0 < cell x e.1 e.2)
    (t : ℕ) (z : Ω B) (hz : P1.bArr (KF B F) (wt F) x t e z ≠ 0) : 0 < cell z e.1 e.2 :=
  P1.bArr_support (KF B F) (wt F) x (fun e z => 0 < cell z e.1 e.2) e hx
    (fun y z h hy => step_pos F e y z h hy) t z hz

/-- 単独重み配列の総和は (1 − q)^t。 -/
theorem sum_bArr {F : ℝ} (hF : 0 < F) (hq : q B F ≤ 1 / 4)
    (x : Ω B) (e : Fin B.I × Fin B.J) (t : ℕ) :
    ∑ z, P1.bArr (KF B F) (wt F) x t e z = (1 - q B F) ^ t :=
  P1.sum_bArr (KF B F) (wt F) x e _ (single_update hF hq e) t

/-- 異なる二セルの二重重み配列の総和は r^t 以下。 -/
theorem sum_cArr_le {F : ℝ} (hF : 0 < F) (hN : n B ^ 2 ≤ F) (hq : q B F ≤ 1 / 4)
    (x : Ω B) (e f : Fin B.I × Fin B.J) (hef : e ≠ f) (t : ℕ) :
    ∑ z, P1.cArr (KF B F) (wt F) x t e f z ≤ (1 - 2 * q B F + 1 / F + 3 * q B F ^ 2) ^ t :=
  P1.sum_cArr_le (KF B F) (wt F) x (KF_nonneg hF hN) (wt_nonneg hF hq) e f _
    (pair_update hF hN hq e f hef) t

/-- 初期に正なセル集合 A のうち、時刻 t に正のまま残る個数が μ/2 未満となる確率の評価。
μ = |A|(1−q)^t、r = 1 − 2q + 1/F + 3q²。 -/
theorem event_bound {F : ℝ} (hF : 0 < F) (hN : n B ^ 2 ≤ F) (hq : q B F ≤ 1 / 4)
    (x : Ω B) (A : Finset (Fin B.I × Fin B.J)) (hA : 0 < A.card)
    (hx : ∀ e ∈ A, 0 < cell x e.1 e.2) (t : ℕ) :
    ∑ z ∈ Finset.univ.filter (fun z : Ω B =>
        ((A.filter fun e => 0 < cell z e.1 e.2).card : ℝ) < A.card * (1 - q B F) ^ t / 2),
        powK (KF B F) t x z ≤
      4 / (A.card * (1 - q B F) ^ t) +
        4 * (((1 - 2 * q B F + 1 / F + 3 * q B F ^ 2) / (1 - q B F) ^ 2) ^ t - 1) := by
  have hr : 0 ≤ 1 - 2 * q B F + 1 / F + 3 * q B F ^ 2 := by
    have : 0 ≤ 1 / F := by positivity
    nlinarith
  have h := P1.event_bound (KF B F) (wt F) x (KF_nonneg hF hN) (B3.KF_row_sum F)
    (wt_nonneg hF hq) (wt_le_one hF hq) A (fun e z => 0 < cell z e.1 e.2)
    (1 - q B F) _ (by linarith) hr hA (fun e _ => single_update hF hq e)
    (fun e _ f _ hef => pair_update hF hN hq e f hef) hx
    (fun e _ y z h hy => step_pos F e y z h hy) t
  simp only [P1.pArr_eq_powK] at h
  convert h using 0
  congr!

end DG.P2
