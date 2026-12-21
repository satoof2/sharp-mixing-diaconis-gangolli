import DG.Core

noncomputable section
open scoped BigOperators
namespace DG.F2
open DG

section
variable {α : Type*} [Fintype α]

theorem E_nonneg {μ f : α → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hf : ∀ x, 0 ≤ f x) : 0 ≤ E μ f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (hf x)

/-- 平均ゼロ（台上で零）の関数の Ent は零。 -/
theorem Ent_eq_zero_of_E_eq_zero {μ f : α → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hf : ∀ x, 0 ≤ f x)
    (h : E μ f = 0) : Ent μ f = 0 := by
  have h0 : ∀ x, μ x * f x = 0 := fun x =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => mul_nonneg (hμ y) (hf y))).1 h x
      (Finset.mem_univ x)
  unfold Ent
  have h2 : E μ (fun x => f x * Real.log (f x)) = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [← mul_assoc, h0 x, zero_mul]
  rw [h2, h]; simp

/-- 平均の線形性（有限重み）。 -/
theorem E_sum {ι : Type*} (s : Finset ι) (μ : α → ℝ) (p : ι → ℝ) (fs : ι → α → ℝ) :
    E μ (fun x => ∑ i ∈ s, p i * fs i x) = ∑ i ∈ s, p i * E μ (fs i) := by
  unfold E
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

/-- 一点・一添字での対数和不等式（零点込み）。 -/
theorem pointwise {μx p f m F M : ℝ} (hμ : 0 ≤ μx) (hp : 0 ≤ p) (hf : 0 ≤ f)
    (hm : μx * f ≤ m) (hm0 : 0 ≤ m) (hF : p * f ≤ F) (hF0 : 0 ≤ F) (hM : 0 < M) :
    μx * ((Real.log F - Real.log M + 1) * (p * f) - F / M * (p * m)) ≤
      μx * (p * (f * Real.log f) - p * f * Real.log m) := by
  rcases hμ.eq_or_lt with h | hμ
  · subst h; simp
  rcases hp.eq_or_lt with h | hp
  · subst h; simp
  rcases hf.eq_or_lt with h | hf
  · subst h
    have : 0 ≤ F / M * (p * m) := mul_nonneg (div_nonneg hF0 hM.le) (mul_nonneg hp.le hm0)
    simp only [mul_zero, zero_mul, Real.log_zero, sub_zero, zero_sub]
    nlinarith
  have hmp : 0 < m := lt_of_lt_of_le (mul_pos hμ hf) hm
  have hFp : 0 < F := lt_of_lt_of_le (mul_pos hp hf) hF
  apply mul_le_mul_of_nonneg_left _ hμ.le
  set t := f * M / (m * F) with ht
  have htp : 0 < t := div_pos (mul_pos hf hM) (mul_pos hmp hFp)
  have hlog : Real.log t = Real.log f + Real.log M - Real.log m - Real.log F := by
    rw [ht, Real.log_div (mul_pos hf hM).ne' (mul_pos hmp hFp).ne',
      Real.log_mul hf.ne' hM.ne', Real.log_mul hmp.ne' hFp.ne']; ring
  have hinv : t⁻¹ = m * F / (f * M) := by rw [ht, inv_div]
  have h1 := Real.one_sub_inv_le_log_of_pos htp
  rw [hlog, hinv] at h1
  have hpf : 0 < p * f := mul_pos hp hf
  have h2 := mul_le_mul_of_nonneg_left h1 hpf.le
  have h3 : p * f * (1 - m * F / (f * M)) = p * f - F / M * (p * m) := by
    field_simp; ring
  rw [h3] at h2
  nlinarith

/-- 関数側凸性（混合の平均が正の場合）。 -/
theorem Ent_sum_le_of_pos {ι : Type*} (s : Finset ι) {μ : α → ℝ} {p : ι → ℝ}
    {fs : ι → α → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hf : ∀ i ∈ s, ∀ x, 0 ≤ fs i x)
    (hM : 0 < E μ (fun x => ∑ i ∈ s, p i * fs i x)) :
    Ent μ (fun x => ∑ i ∈ s, p i * fs i x) ≤ ∑ i ∈ s, p i * Ent μ (fs i) := by
  set F : α → ℝ := fun x => ∑ i ∈ s, p i * fs i x with hFdef
  set M := E μ F with hMdef
  set m : ι → ℝ := fun i => E μ (fs i) with hmdef
  have hMm : M = ∑ i ∈ s, p i * m i := E_sum s μ p fs
  have hF0 : ∀ x, 0 ≤ F x := fun x =>
    Finset.sum_nonneg fun i hi => mul_nonneg (hp i hi) (hf i hi x)
  have hm0 : ∀ i ∈ s, 0 ≤ m i := fun i hi => E_nonneg hμ (hf i hi)
  have hmx : ∀ i ∈ s, ∀ x, μ x * fs i x ≤ m i := fun i hi x =>
    Finset.single_le_sum (f := fun y => μ y * fs i y)
      (fun y _ => mul_nonneg (hμ y) (hf i hi y)) (Finset.mem_univ x)
  have hFx : ∀ i ∈ s, ∀ x, p i * fs i x ≤ F x := fun i hi x =>
    Finset.single_le_sum (f := fun j => p j * fs j x)
      (fun j hj => mul_nonneg (hp j hj) (hf j hj x)) hi
  have key : ∑ x, ∑ i ∈ s, μ x * ((Real.log (F x) - Real.log M + 1) * (p i * fs i x)
        - F x / M * (p i * m i)) ≤
      ∑ x, ∑ i ∈ s, μ x * (p i * (fs i x * Real.log (fs i x))
        - p i * fs i x * Real.log (m i)) :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i hi =>
      pointwise (hμ x) (hp i hi) (hf i hi x) (hmx i hi x) (hm0 i hi) (hFx i hi x)
        (hF0 x) hM
  have hL : ∑ x, ∑ i ∈ s, μ x * ((Real.log (F x) - Real.log M + 1) * (p i * fs i x)
        - F x / M * (p i * m i)) =
      E μ (fun x => F x * Real.log (F x)) - M * Real.log M := by
    have h1 : ∀ x, ∑ i ∈ s, μ x * ((Real.log (F x) - Real.log M + 1) * (p i * fs i x)
        - F x / M * (p i * m i)) =
        μ x * (F x * Real.log (F x)) - μ x * F x * Real.log M := by
      intro x
      have : ∑ i ∈ s, μ x * ((Real.log (F x) - Real.log M + 1) * (p i * fs i x)
          - F x / M * (p i * m i)) =
          μ x * (Real.log (F x) - Real.log M + 1) * (∑ i ∈ s, p i * fs i x)
            - μ x * F x / M * (∑ i ∈ s, p i * m i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, ← hMm]
      change μ x * (Real.log (F x) - Real.log M + 1) * F x - μ x * F x / M * M = _
      field_simp; ring
    rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rfl
  have hR : ∑ x, ∑ i ∈ s, μ x * (p i * (fs i x * Real.log (fs i x))
        - p i * fs i x * Real.log (m i)) = ∑ i ∈ s, p i * Ent μ (fs i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∀ x, μ x * (p i * (fs i x * Real.log (fs i x))
        - p i * fs i x * Real.log (m i)) =
        p i * (μ x * (fs i x * Real.log (fs i x))) - p i * Real.log (m i) * (μ x * fs i x) :=
      fun x => by ring
    rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    unfold Ent
    change p i * E μ _ - p i * Real.log (m i) * m i = _
    ring
  rw [← hR]
  change E μ (fun x => F x * Real.log (F x)) - M * Real.log M ≤ _
  rw [← hL]
  exact key

/-- 個別平均ゼロの項は寄与しない。 -/
theorem mul_Ent_eq_zero_of_mul_E_eq_zero {μ f : α → ℝ} {p : ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (hf : ∀ x, 0 ≤ f x) (h : p * E μ f = 0) : p * Ent μ f = 0 := by
  rcases mul_eq_zero.1 h with h | h
  · rw [h, zero_mul]
  · rw [Ent_eq_zero_of_E_eq_zero hμ hf h, mul_zero]

/-- 混合の平均がゼロなら両辺ゼロ。 -/
theorem Ent_sum_le_of_E_eq_zero {ι : Type*} (s : Finset ι) {μ : α → ℝ} {p : ι → ℝ}
    {fs : ι → α → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hf : ∀ i ∈ s, ∀ x, 0 ≤ fs i x)
    (hM : E μ (fun x => ∑ i ∈ s, p i * fs i x) = 0) :
    Ent μ (fun x => ∑ i ∈ s, p i * fs i x) = 0 ∧ ∑ i ∈ s, p i * Ent μ (fs i) = 0 := by
  have hF0 : ∀ x, 0 ≤ ∑ i ∈ s, p i * fs i x := fun x =>
    Finset.sum_nonneg fun i hi => mul_nonneg (hp i hi) (hf i hi x)
  refine ⟨Ent_eq_zero_of_E_eq_zero hμ hF0 hM, ?_⟩
  rw [E_sum] at hM
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i hi => mul_nonneg (hp i hi) (E_nonneg hμ (hf i hi)))).1 hM
  exact Finset.sum_eq_zero fun i hi =>
    mul_Ent_eq_zero_of_mul_E_eq_zero hμ (hf i hi) (hz i hi)

/-- 関数側凸性: 非負重みの有限混合（Σp=1 も μ の確率性も不要、台外の値は任意）。 -/
theorem Ent_sum_le {ι : Type*} (s : Finset ι) {μ : α → ℝ} {p : ι → ℝ}
    {fs : ι → α → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hf : ∀ i ∈ s, ∀ x, 0 ≤ fs i x) :
    Ent μ (fun x => ∑ i ∈ s, p i * fs i x) ≤ ∑ i ∈ s, p i * Ent μ (fs i) := by
  have hF0 : ∀ x, 0 ≤ ∑ i ∈ s, p i * fs i x := fun x =>
    Finset.sum_nonneg fun i hi => mul_nonneg (hp i hi) (hf i hi x)
  rcases (E_nonneg hμ hF0).eq_or_lt with h | h
  · have := Ent_sum_le_of_E_eq_zero s hμ hp hf h.symm
    rw [this.1, this.2]
  · exact Ent_sum_le_of_pos s hμ hp hf h

/-- 有限型の添字全体での版。 -/
theorem Ent_mix_le {ι : Type*} [Fintype ι] {μ : α → ℝ} {p : ι → ℝ} {fs : ι → α → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hp : ∀ i, 0 ≤ p i) (hf : ∀ i x, 0 ≤ fs i x) :
    Ent μ (fun x => ∑ i, p i * fs i x) ≤ ∑ i, p i * Ent μ (fs i) :=
  Ent_sum_le Finset.univ hμ (fun i _ => hp i) (fun i _ => hf i)

/-- 二点混合。 -/
theorem Ent_two_le {μ f g : α → ℝ} {a b : ℝ} (hμ : ∀ x, 0 ≤ μ x) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    Ent μ (fun x => a * f x + b * g x) ≤ a * Ent μ f + b * Ent μ g := by
  have := Ent_mix_le (ι := Fin 2) (μ := μ) (p := ![a, b]) (fs := ![f, g]) hμ
    (fun i => by fin_cases i <;> simpa) (fun i x => by fin_cases i <;> simp [hf x, hg x])
  simpa [Fin.sum_univ_two] using this

/-- 重み w で添字付けた関数族の点ごと混合。 -/
theorem Ent_kernel_mix_le {β : Type*} [Fintype β] {μ : α → ℝ} {w : β → ℝ}
    {fs : β → α → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hw : ∀ y, 0 ≤ w y) (hf : ∀ y x, 0 ≤ fs y x) :
    Ent μ (fun x => ∑ y, w y * fs y x) ≤ ∑ y, w y * Ent μ (fs y) :=
  Ent_mix_le hμ hw hf
end

end DG.F2
