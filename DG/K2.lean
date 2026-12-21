import DG.K1
import DG.D1
import DG.F3
import DG.M1

noncomputable section
set_option linter.unusedSectionVars false
open scoped BigOperators
namespace DG.K2
open DG

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- 弱い分散評価（H4・I2 から供給される入力）:
0 ≤ h ≤ a、k ≥ 1 について Var_π h ≤ C k L Dir_H h + C a²/k。 -/
def WeakVar (H : Kernel α) (C L : ℝ) : Prop :=
  ∀ a k : ℝ, 0 ≤ a → 1 ≤ k → ∀ h : α → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ a) →
    Var π h ≤ C * k * L * Dir H h + C * a ^ 2 / k

/-- 切断の高さ a = exp(16(U+1))。 -/
def aK (U : ℝ) : ℝ := Real.exp (16 * (U + 1))

/-- k = max(1, 32 C a²)。 -/
def kK (C U : ℝ) : ℝ := max 1 (32 * C * aK U ^ 2)

/-- c₀ = C k log(32 a²)。s ≥ c₀ L で重なりが成り立つ。 -/
def c0 (C U : ℝ) : ℝ := C * kK C U * Real.log (32 * aK U ^ 2)

/-! ### 核の作用の基本性質 -/

theorem act_le {H : Kernel α} (hH : IsMarkov H) {h : α → ℝ} {a : ℝ}
    (hh : ∀ x, h x ≤ a) (x : α) : act H h x ≤ a := by
  have : act H h x ≤ act H (fun _ => a) x := F3.E_mono (hH x).1 hh
  rwa [D1.act_const H hH] at this

theorem act_powK_bounds {H : Kernel α} (hH : IsMarkov H) {h : α → ℝ} {a : ℝ}
    (hh : ∀ x, 0 ≤ h x ∧ h x ≤ a) (t : ℕ) (x : α) :
    0 ≤ act (powK H t) h x ∧ act (powK H t) h x ≤ a := by
  induction t generalizing x with
  | zero => rw [D1.act_powK_zero]; exact hh x
  | succ t ih =>
    rw [D1.act_powK_succ']
    exact ⟨M1.act_nonneg hH (fun y => (ih y).1) x, act_le hH (fun y => (ih y).2) x⟩

theorem act_powK_nonneg {H : Kernel α} (hH : IsMarkov H) {h : α → ℝ}
    (hh : ∀ x, 0 ≤ h x) (t : ℕ) (x : α) : 0 ≤ act (powK H t) h x := by
  induction t generalizing x with
  | zero => rw [D1.act_powK_zero]; exact hh x
  | succ t ih =>
    rw [D1.act_powK_succ']
    exact M1.act_nonneg hH ih x

theorem E_act_powK {H : Kernel α} (hstat : ∀ y, ∑ x, π x * H x y = π y)
    (h : α → ℝ) (t : ℕ) : E π (act (powK H t) h) = E π h := by
  induction t with
  | zero => rw [D1.act_powK_zero]
  | succ t ih => rw [D1.act_powK_succ', K1.E_act hstat, ih]

/-! ### 分散の評価 -/

theorem Var_le_sq [Nonempty α] {h : α → ℝ} {a : ℝ} (hh : ∀ x, 0 ≤ h x ∧ h x ≤ a) :
    Var π h ≤ a ^ 2 := by
  have hp := M1.prob_π (α := α)
  unfold Var
  have h1 : E π (fun x => h x ^ 2) ≤ E π (fun _ => a ^ 2) :=
    F3.E_mono hp.1 fun x => pow_le_pow_left₀ (hh x).1 (hh x).2 2
  have h2 : E π (fun _ : α => a ^ 2) = a ^ 2 := by
    unfold E; rw [← Finset.sum_mul, hp.2, one_mul]
  nlinarith [sq_nonneg (E π h)]

theorem Var_eq [Nonempty α] (h : α → ℝ) :
    Var π h = E π (fun x => (h x - E π h) ^ 2) := by
  have hp := M1.prob_π (α := α)
  unfold Var
  have key : ∀ c : ℝ, E π (fun x => (h x - c) ^ 2) =
      E π (fun x => h x ^ 2) - 2 * c * E π h + c ^ 2 * ∑ x : α, π x := by
    intro c
    unfold E
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have this := key (E π h)
  rw [this, hp.2]; ring

/-- Cauchy–Schwarz: E_π |h − E_π h| ≤ √Var_π h。 -/
theorem E_abs_sub_le_sqrt [Nonempty α] (h : α → ℝ) :
    E π (fun x => |h x - E π h|) ≤ Real.sqrt (Var π h) := by
  have hp := M1.prob_π (α := α)
  have h1 := K1.sq_wavg_le π (fun x => |h x - E π h|) hp.1 hp.2
  simp only [sq_abs] at h1
  rw [Var_eq]
  apply Real.le_sqrt_of_sq_le
  exact h1

/-! ### スカラー漸化式 -/

/-- V_j ≤ M (V_j − V_{j+1}) + b、M ≥ 1 なら V_s − b ≤ (1 − 1/M)^s (V_0 − b)。 -/
theorem recurrence {V : ℕ → ℝ} {M b : ℝ} (hM : 1 ≤ M)
    (h : ∀ j, V j ≤ M * (V j - V (j + 1)) + b) (s : ℕ) :
    V s - b ≤ (1 - 1 / M) ^ s * (V 0 - b) := by
  have hM0 : 0 < M := by linarith
  have hθ : 0 ≤ 1 - 1 / M := by
    rw [sub_nonneg, div_le_one hM0]; exact hM
  induction s with
  | zero => simp
  | succ s ih =>
    have step : V (s + 1) - b ≤ (1 - 1 / M) * (V s - b) := by
      have := h s
      have e : (1 - 1 / M) * (V s - b) = V s - b - (V s - b) / M := by field_simp; ring
      rw [e, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hM0]
      nlinarith
    calc V (s + 1) - b ≤ (1 - 1 / M) * (V s - b) := step
      _ ≤ (1 - 1 / M) * ((1 - 1 / M) ^ s * (V 0 - b)) :=
          mul_le_mul_of_nonneg_left ih hθ
      _ = (1 - 1 / M) ^ (s + 1) * (V 0 - b) := by ring

theorem one_sub_pow_le_exp {θ : ℝ} (h0 : 0 ≤ 1 - θ) (s : ℕ) :
    (1 - θ) ^ s ≤ Real.exp (-(s * θ)) := by
  have h1 : 1 - θ ≤ Real.exp (-θ) := by
    have := Real.add_one_le_exp (-θ); linarith
  calc (1 - θ) ^ s ≤ Real.exp (-θ) ^ s := pow_le_pow_left₀ h0 h1 s
    _ = Real.exp (-(s * θ)) := by rw [← Real.exp_nat_mul]; ring_nf

/-! ### 分散の減衰 -/

/-- 弱い分散評価と K1 から: 0 ≤ h ≤ a、k ≥ 1、M = C k L ≥ 1 なら
Var_π(H^s h) ≤ C a²/k + (1 − 1/M)^s a²。 -/
theorem var_decay [Nonempty α] {H : Kernel α} (hH : IsMarkov H)
    (hstat : ∀ y, ∑ x, π x * H x y = π y) (hlazy : ∀ x, 1 / 2 ≤ H x x)
    {C L : ℝ} (hW : WeakVar H C L) {a k : ℝ} (ha : 0 ≤ a) (hk : 1 ≤ k)
    (hM : 1 ≤ C * k * L) (hC : 0 ≤ C) {h : α → ℝ} (hh : ∀ x, 0 ≤ h x ∧ h x ≤ a) (s : ℕ) :
    Var π (act (powK H s) h) ≤ C * a ^ 2 / k + (1 - 1 / (C * k * L)) ^ s * a ^ 2 := by
  set V : ℕ → ℝ := fun j => Var π (act (powK H j) h)
  have hrec : ∀ j, V j ≤ C * k * L * (V j - V (j + 1)) + C * a ^ 2 / k := by
    intro j
    have h1 := hW a k ha hk _ (act_powK_bounds hH hh j)
    have h2 := K1.var_sub_var_act_ge_dir hH hstat hlazy (act (powK H j) h)
    have hML : 0 ≤ C * k * L := by linarith
    have h3 : V (j + 1) = Var π (act H (act (powK H j) h)) := by
      simp only [V]; rw [D1.act_powK_succ']
    rw [h3]
    nlinarith [mul_le_mul_of_nonneg_left h2 hML]
  have h4 := recurrence hM hrec s
  have hθ : 0 ≤ 1 - 1 / (C * k * L) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hM
  have hb : 0 ≤ C * a ^ 2 / k := by positivity
  have hV0 : V 0 - C * a ^ 2 / k ≤ a ^ 2 := by
    have : V 0 ≤ a ^ 2 := Var_le_sq (act_powK_bounds hH hh 0)
    linarith
  have h5 : (1 - 1 / (C * k * L)) ^ s * (V 0 - C * a ^ 2 / k) ≤
      (1 - 1 / (C * k * L)) ^ s * a ^ 2 :=
    mul_le_mul_of_nonneg_left hV0 (pow_nonneg hθ s)
  simp only [V] at h4 h5 ⊢
  linarith

/-! ### 定数の評価 -/

theorem aK_gt_one {U : ℝ} (hU : 0 ≤ U) : 1 < aK U := by
  unfold aK; exact Real.one_lt_exp_iff.2 (by linarith)

theorem log_aK (U : ℝ) : Real.log (aK U) = 16 * (U + 1) := by
  unfold aK; exact Real.log_exp _

theorem one_le_kK (C U : ℝ) : 1 ≤ kK C U := le_max_left _ _

/-- 捨てる質量 (U + e⁻¹)/log a ≤ 1/16。 -/
theorem trunc_small {U : ℝ} (hU : 0 ≤ U) :
    (U + Real.exp (-1)) / Real.log (aK U) ≤ 1 / 16 := by
  rw [log_aK, div_le_iff₀ (by linarith)]
  have : Real.exp (-1) ≤ 1 := by
    rw [Real.exp_le_one_iff]; norm_num
  linarith

theorem b_small (C U : ℝ) : C * aK U ^ 2 / kK C U ≤ 1 / 32 := by
  have hk : 0 < kK C U := lt_of_lt_of_le one_pos (one_le_kK C U)
  rw [div_le_iff₀ hk]
  have : 32 * C * aK U ^ 2 ≤ kK C U := le_max_right _ _
  linarith

theorem exp_term_small {C L U : ℝ} (hC : 1 ≤ C) (hL : 1 ≤ L) (hU : 0 ≤ U) {s : ℕ}
    (hs : c0 C U * L ≤ s) :
    (1 - 1 / (C * kK C U * L)) ^ s * aK U ^ 2 ≤ 1 / 32 := by
  set k := kK C U
  set a := aK U
  have hk := one_le_kK C U
  have ha : 1 < a := aK_gt_one hU
  have hM : 1 ≤ C * k * L := by
    have : 1 ≤ C * k := one_le_mul_of_one_le_of_one_le hC hk
    exact one_le_mul_of_one_le_of_one_le this hL
  have hM0 : 0 < C * k * L := by linarith
  have hθ : 0 ≤ 1 - 1 / (C * k * L) := by
    rw [sub_nonneg, div_le_one hM0]; exact hM
  have h1 := one_sub_pow_le_exp hθ s
  have ha2 : 0 < 32 * a ^ 2 := by positivity
  have hsθ : Real.log (32 * a ^ 2) ≤ s * (1 / (C * k * L)) := by
    rw [mul_one_div, le_div_iff₀ hM0]
    have : c0 C U * L = Real.log (32 * a ^ 2) * (C * k * L) := by
      simp only [c0, k, a]; ring
    linarith
  have h2 : Real.exp (-(s * (1 / (C * k * L)))) ≤ Real.exp (-Real.log (32 * a ^ 2)) :=
    Real.exp_le_exp.2 (by linarith)
  rw [Real.exp_neg (Real.log (32 * a ^ 2)), Real.exp_log ha2] at h2
  have h3 : (1 - 1 / (C * k * L)) ^ s ≤ (32 * a ^ 2)⁻¹ := h1.trans h2
  calc (1 - 1 / (C * k * L)) ^ s * a ^ 2 ≤ (32 * a ^ 2)⁻¹ * a ^ 2 :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = 1 / 32 := by field_simp; ring

/-! ### 重なり -/

/-- 切断による分解からの TV 評価:
E_π|H^s f − 1|/2 ≤ m + √V/2、m = E_π(f − min f a)。 -/
theorem tv_le [Nonempty α] {H : Kernel α} (hH : IsMarkov H)
    (hstat : ∀ y, ∑ x, π x * H x y = π y) {f : α → ℝ} (hf : Density π f) (a : ℝ)
    (s : ℕ) :
    E π (fun x => |act (powK H s) f x - 1|) / 2 ≤
      E π (fun x => f x - min (f x) a) +
        Real.sqrt (Var π (act (powK H s) (fun x => min (f x) a))) / 2 := by
  have hp := M1.prob_π (α := α)
  set h : α → ℝ := fun x => min (f x) a
  set g : α → ℝ := fun x => f x - h x
  set m := E π g
  have hg0 : ∀ x, 0 ≤ g x := fun x => sub_nonneg.2 (min_le_left _ _)
  have hdec : ∀ x, act (powK H s) f x = act (powK H s) g x + act (powK H s) h x := by
    intro x
    have := M1.act_sub (powK H s) f h x
    simp only [g]; linarith
  have hEh : E π h = 1 - m := by
    have := M1.E_sub π f h
    simp only [m, g]; rw [this, hf.2]; ring
  have hEg : E π (act (powK H s) g) = m := E_act_powK hstat g s
  have hEhs : E π (act (powK H s) h) = E π h := E_act_powK hstat h s
  have hpt : ∀ x, |act (powK H s) f x - 1| ≤
      act (powK H s) g x + |act (powK H s) h x - E π (act (powK H s) h)| + m := by
    intro x
    rw [hdec, hEhs, hEh]
    have hgx := act_powK_nonneg hH hg0 s x
    have hm : 0 ≤ m := F3.E_nonneg hp.1 hg0
    calc |act (powK H s) g x + act (powK H s) h x - 1|
        = |act (powK H s) g x + (act (powK H s) h x - (1 - m)) - m| := by ring_nf
      _ ≤ |act (powK H s) g x + (act (powK H s) h x - (1 - m))| + |m| := abs_sub _ _
      _ ≤ |act (powK H s) g x| + |act (powK H s) h x - (1 - m)| + |m| := by
          gcongr; exact abs_add _ _
      _ = _ := by rw [abs_of_nonneg hgx, abs_of_nonneg hm]
  have h1 := F3.E_mono hp.1 hpt
  have hsum : E π (fun x => act (powK H s) g x +
      |act (powK H s) h x - E π (act (powK H s) h)| + m) =
      m + E π (fun x => |act (powK H s) h x - E π (act (powK H s) h)|) + m := by
    rw [F3.E_add, F3.E_add, hEg]
    congr 1
    unfold E; rw [← Finset.sum_mul, hp.2, one_mul]
  rw [hsum] at h1
  have h2 := E_abs_sub_le_sqrt (act (powK H s) h)
  linarith

/-- K2: 弱い分散評価の下で、s ≥ c₀ L なら有界 Ent の密度は重なる。 -/
theorem overlap [Nonempty α] {H : Kernel α} (hH : IsMarkov H)
    (hstat : ∀ y, ∑ x, π x * H x y = π y) (hlazy : ∀ x, 1 / 2 ≤ H x x)
    {C L U : ℝ} (hC : 1 ≤ C) (hL : 1 ≤ L) (hU : 0 ≤ U) (hW : WeakVar H C L)
    {s : ℕ} (hs : c0 C U * L ≤ s) : M1.Overlap H U s := by
  intro f hf hEnt
  have hp := M1.prob_π (α := α)
  set a := aK U
  set k := kK C U
  have ha : 1 < a := aK_gt_one hU
  have hk : 1 ≤ k := one_le_kK C U
  have hM : 1 ≤ C * k * L :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hk) hL
  have hh : ∀ x, 0 ≤ min (f x) a ∧ min (f x) a ≤ a :=
    fun x => ⟨le_min (hf.1 x) (by linarith), min_le_right _ _⟩
  have hV := var_decay hH hstat hlazy hW (by linarith) hk hM (by linarith) hh s
  have hb := b_small C U
  have he := exp_term_small hC hL hU hs
  have hV16 : Var π (act (powK H s) fun x => min (f x) a) ≤ 1 / 16 := by
    simp only [a, k] at hV hb he ⊢; linarith
  have hsq : Real.sqrt (Var π (act (powK H s) fun x => min (f x) a)) ≤ 1 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hm : E π (fun x => f x - min (f x) a) ≤ 1 / 16 := by
    have h1 := F3.trunc_mass_le hp hf ha
    have h2 : (Ent π f + Real.exp (-1)) / Real.log a ≤ (U + Real.exp (-1)) / Real.log a :=
      div_le_div_of_nonneg_right (by linarith) (Real.log_pos ha).le
    exact h1.trans (h2.trans (trunc_small hU))
  have := tv_le hH hstat hf a s
  linarith

/-- s を c₀ L 以上の最小の自然数に取る版。 -/
theorem overlap_ceil [Nonempty α] {H : Kernel α} (hH : IsMarkov H)
    (hstat : ∀ y, ∑ x, π x * H x y = π y) (hlazy : ∀ x, 1 / 2 ≤ H x x)
    {C L U : ℝ} (hC : 1 ≤ C) (hL : 1 ≤ L) (hU : 0 ≤ U) (hW : WeakVar H C L) :
    M1.Overlap H U ⌈c0 C U * L⌉₊ :=
  overlap hH hstat hlazy hC hL hU hW (Nat.le_ceil _)

end DG.K2
