import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.Floor.Semiring

noncomputable section
namespace DG.U1

/-! ### 定数と時間 -/

/-- d = log(4/3)。 -/
def d : ℝ := Real.log (4 / 3)
/-- b = log(1 + δ(M+1))。 -/
def b (δ M : ℝ) : ℝ := Real.log (1 + δ * (M + 1))
/-- t₀ = ⌈A L log(N log N)⌉。 -/
def t0 (A L N : ℝ) : ℕ := ⌈A * L * Real.log (N * Real.log N)⌉₊
/-- s = ⌈c L⌉。 -/
def sBlock (c L : ℝ) : ℕ := ⌈c * L⌉₊
/-- j = ⌈(b + log(1/ε)) / d⌉。 -/
def jBlocks (δ M ε : ℝ) : ℕ := ⌈(b δ M + Real.log (1 / ε)) / d⌉₊
/-- 上界係数 2A+1+(c+1)((b+1)/d+1)。 -/
def coef (A c δ M : ℝ) : ℝ := 2 * A + 1 + (c + 1) * ((b δ M + 1) / d + 1)

theorem d_pos : 0 < d := Real.log_pos (by norm_num)

theorem b_nonneg {δ M : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M) : 0 ≤ b δ M :=
  Real.log_nonneg (by nlinarith)

theorem coef_pos {A c δ M : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hM : 0 ≤ M) :
    0 < coef A c δ M := by
  unfold coef
  have := b_nonneg hδ hM
  have : 0 ≤ (b δ M + 1) / d := div_nonneg (by linarith) d_pos.le
  nlinarith

/-! ### 自然数の天井・冪の小補題 -/

/-- x ≤ y, 0 ≤ y なら ⌈x⌉ ≤ y + 1。 -/
theorem natCeil_le_add_one {x y : ℝ} (h : x ≤ y) (hy : 0 ≤ y) : (⌈x⌉₊ : ℝ) ≤ y + 1 :=
  le_trans (Nat.cast_le.mpr (Nat.ceil_mono h)) (Nat.ceil_lt_add_one hy).le

/-- (3/4)^j = exp(−j d)。 -/
theorem pow_three_fourths (j : ℕ) : (3 / 4 : ℝ) ^ j = Real.exp (-(j * d)) := by
  have h : Real.log (3 / 4 : ℝ) = -d := by
    unfold d
    rw [show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, Real.log_inv]
  rw [show -((j : ℝ) * d) = j * Real.log (3 / 4) by rw [h]; ring, Real.exp_nat_mul,
    Real.exp_log (by norm_num)]

/-- log N! ≤ N log N。 -/
theorem log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have hle : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast N.factorial_le_pow
  calc Real.log (N.factorial : ℝ) ≤ Real.log ((N : ℝ) ^ N) := Real.log_le_log hf hle
    _ = N * Real.log N := Real.log_pow N _

/-- 等比収縮の反復: a (k+1) ≤ r a k, 0 ≤ r なら a j ≤ r^j a 0。 -/
theorem geom_iter {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r) (h : ∀ k, a (k + 1) ≤ r * a k) :
    ∀ j, a j ≤ r ^ j * a 0
  | 0 => by simp
  | j + 1 => by
    calc a (j + 1) ≤ r * a j := h j
      _ ≤ r * (r ^ j * a 0) := mul_le_mul_of_nonneg_left (geom_iter hr h j) hr
      _ = r ^ (j + 1) * a 0 := by ring

/-! ### v = log(N/ε) の評価 -/

section
variable {N ε : ℝ}

theorem v_ge_one (hN : 3 ≤ N) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) : 1 ≤ Real.log (N / ε) := by
  have h6 : 6 ≤ N / ε := by rw [le_div_iff₀ hε]; linarith
  have he : Real.exp 1 ≤ N / ε := by linarith [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (N / ε) := Real.log_le_log (Real.exp_pos 1) he

theorem log_inv_le_v (hN : 1 ≤ N) (hε : 0 < ε) :
    Real.log (1 / ε) ≤ Real.log (N / ε) := by
  apply Real.log_le_log (by positivity)
  exact div_le_div_of_nonneg_right hN hε.le

theorem log_N_log_N_le (hN : 3 ≤ N) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    Real.log (N * Real.log N) ≤ 2 * Real.log (N / ε) := by
  have hN0 : 0 < N := by linarith
  have hlN : 0 < Real.log N := Real.log_pos (by linarith)
  have hlN' : Real.log N ≤ N := by linarith [Real.log_le_sub_one_of_pos hN0]
  have h1 : Real.log (N * Real.log N) ≤ 2 * Real.log N := by
    rw [Real.log_mul hN0.ne' hlN.ne']
    linarith [Real.log_le_log hlN hlN']
  have h2 : Real.log N ≤ Real.log (N / ε) := by
    apply Real.log_le_log hN0
    rw [le_div_iff₀ hε]; nlinarith
  linarith

theorem N_log_N_pos (hN : 3 ≤ N) : 0 < N * Real.log N :=
  mul_pos (by linarith) (Real.log_pos (by linarith))

end

/-! ### 天井の評価 -/

section
variable {A L N c δ M ε : ℝ}

/-- t₀ ≤ (2A+1) L v。 -/
theorem t0_le (hA : 0 ≤ A) (hL : 1 ≤ L) (hN : 3 ≤ N) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    (t0 A L N : ℝ) ≤ (2 * A + 1) * L * Real.log (N / ε) := by
  have hv := v_ge_one hN hε hε2
  have hl := log_N_log_N_le hN hε hε2
  have hAL : 0 ≤ A * L := mul_nonneg hA (by linarith)
  have hx : A * L * Real.log (N * Real.log N) ≤ A * L * (2 * Real.log (N / ε)) :=
    mul_le_mul_of_nonneg_left hl hAL
  have k := natCeil_le_add_one hx (by positivity)
  unfold t0
  have : 1 ≤ L * Real.log (N / ε) := by nlinarith
  nlinarith

/-- s ≤ (c+1) L。 -/
theorem sBlock_le (hc : 0 ≤ c) (hL : 1 ≤ L) : (sBlock c L : ℝ) ≤ (c + 1) * L := by
  unfold sBlock
  have k := natCeil_le_add_one (le_refl (c * L)) (by nlinarith)
  nlinarith

/-- j ≤ ((b+1)/d+1) v。 -/
theorem jBlocks_le (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hN : 3 ≤ N) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    (jBlocks δ M ε : ℝ) ≤ ((b δ M + 1) / d + 1) * Real.log (N / ε) := by
  set v := Real.log (N / ε)
  have hv : 1 ≤ v := v_ge_one hN hε hε2
  have hb := b_nonneg hδ hM
  have hd := d_pos
  have hi : Real.log (1 / ε) ≤ v := log_inv_le_v (by linarith) hε
  have hx : (b δ M + Real.log (1 / ε)) / d ≤ (b δ M + 1) * v / d := by
    apply div_le_div_of_nonneg_right _ hd.le
    nlinarith
  have k := natCeil_le_add_one hx (div_nonneg (by nlinarith) hd.le)
  unfold jBlocks
  have e : ((b δ M + 1) / d + 1) * v = (b δ M + 1) * v / d + v := by ring
  rw [e]; linarith

/-- 二つの時間コストの和: t₀ + s j ≤ coef · L · log(N/ε)。 -/
theorem time_le (hA : 0 ≤ A) (hL : 1 ≤ L) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hN : 3 ≤ N) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ((t0 A L N + sBlock c L * jBlocks δ M ε : ℕ) : ℝ) ≤
      coef A c δ M * L * Real.log (N / ε) := by
  push_cast
  have h1 := t0_le hA hL hN hε hε2
  have h2 := sBlock_le hc hL
  have h3 := jBlocks_le hδ hM hN hε hε2
  have hv := v_ge_one hN hε hε2
  have hj : (0 : ℝ) ≤ jBlocks δ M ε := Nat.cast_nonneg _
  have hcL : 0 ≤ (c + 1) * L := by nlinarith
  have h4 : (sBlock c L : ℝ) * jBlocks δ M ε ≤
      (c + 1) * L * (((b δ M + 1) / d + 1) * Real.log (N / ε)) :=
    mul_le_mul h2 h3 hj hcL
  unfold coef
  nlinarith

/-! ### 十分性 -/

/-- t ≥ A L log X（X > 0, A L > 0）なら exp(−t/(AL)) X ≤ 1。 -/
theorem exp_decay_le_one {t X : ℝ} (hAL : 0 < A * L) (hX : 0 < X)
    (ht : A * L * Real.log X ≤ t) : Real.exp (-(t / (A * L))) * X ≤ 1 := by
  have h : Real.log X ≤ t / (A * L) := by rw [le_div_iff₀ hAL]; linarith
  calc Real.exp (-(t / (A * L))) * X = Real.exp (Real.log X - t / (A * L)) := by
        rw [Real.exp_sub, Real.exp_log hX]; rw [Real.exp_neg]; field_simp
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

/-- t₀ の十分性: exp(−t₀/(AL)) · N log N ≤ 1。 -/
theorem t0_suff (hAL : 0 < A * L) (hN : 3 ≤ N) :
    Real.exp (-((t0 A L N : ℝ) / (A * L))) * (N * Real.log N) ≤ 1 :=
  exp_decay_le_one hAL (N_log_N_pos hN) (Nat.le_ceil _)

/-- 初期 Ent ≤ N log N なら t₀ 後の Decay の右辺は M+1 以下。 -/
theorem t0_decay_le {e₀ m : ℝ} (hAL : 0 < A * L) (hN : 3 ≤ N) (he : e₀ ≤ N * Real.log N)
    (hm : m ≤ M) :
    Real.exp (-((t0 A L N : ℝ) / (A * L))) * e₀ + m ≤ M + 1 := by
  have k := t0_suff hAL hN (A := A)
  have := mul_le_mul_of_nonneg_left he (Real.exp_pos (-((t0 A L N : ℝ) / (A * L)))).le
  linarith

/-- j の十分性（一般形）: K > 0, j d ≥ log K + log(1/ε) なら (3/4)^j K ≤ ε。 -/
theorem geom_suff {K : ℝ} {j : ℕ} (hK : 0 < K) (hε : 0 < ε)
    (hj : Real.log K + Real.log (1 / ε) ≤ j * d) : (3 / 4 : ℝ) ^ j * K ≤ ε := by
  rw [pow_three_fourths]
  have hl : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
  calc Real.exp (-(j * d)) * K = Real.exp (-(j * d) + Real.log K) := by
        rw [Real.exp_add, Real.exp_log hK]
    _ ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr (by linarith)
    _ = ε := Real.exp_log hε

/-- j ブロックの十分性: (3/4)^j (1 + δ(M+1)) ≤ ε。 -/
theorem jBlocks_suff (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hε : 0 < ε) :
    (3 / 4 : ℝ) ^ jBlocks δ M ε * (1 + δ * (M + 1)) ≤ ε := by
  apply geom_suff (by nlinarith) hε
  have h := Nat.le_ceil ((b δ M + Real.log (1 / ε)) / d)
  rw [div_le_iff₀ d_pos] at h
  exact h

end

end DG.U1
