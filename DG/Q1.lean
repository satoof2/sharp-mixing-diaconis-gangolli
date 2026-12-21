import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Semiring

noncomputable section
namespace DG.Q1
open Real Filter Topology

/-! 数値補題: t の床、b と r の指数評価、C₀ と閾値の選択。
記号: q = N/F, L = F/N (L q = 1), 1/F = q/N, b = (1-q)^t,
r = 1 - 2q + 1/F + 3q², t = ⌊L (log N - C₀)⌋₊。 -/

/-! ### t の床 -/

theorem floor_mul_le {L q x : ℝ} (hLq : L * q = 1) (hq : 0 < q) (hx : 0 ≤ x) :
    (⌊L * x⌋₊ : ℝ) * q ≤ x := by
  have hL : 0 ≤ L := by
    by_contra h; push_neg at h; nlinarith
  have h1 : (⌊L * x⌋₊ : ℝ) ≤ L * x := Nat.floor_le (mul_nonneg hL hx)
  calc (⌊L * x⌋₊ : ℝ) * q ≤ L * x * q := mul_le_mul_of_nonneg_right h1 hq.le
    _ = x := by rw [mul_comm L x, mul_assoc, hLq, mul_one]

theorem lt_floor_add_one' (y : ℝ) : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y

/-- tHit ≥ t+1 なら tHit > L(log N − C₀)。 -/
theorem lt_of_floor_succ_le (y : ℝ) {k : ℕ} (hk : ⌊y⌋₊ + 1 ≤ k) : y < (k : ℝ) := by
  have h : ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
  push_cast at h
  linarith [Nat.lt_floor_add_one y]

/-! ### b の評価 -/

theorem neg_log_one_sub_le {q : ℝ} (hq1 : q < 1) :
    -Real.log (1 - q) ≤ q / (1 - q) := by
  have hp : 0 < 1 - q := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hp
  have h2 : 1 - (1 - q)⁻¹ = -(q / (1 - q)) := by field_simp
  linarith

theorem div_one_sub_le {q : ℝ} (hq : q ≤ 1 / 2) :
    q / (1 - q) ≤ q + 2 * q ^ 2 := by
  have hp : 0 < 1 - q := by linarith
  rw [div_le_iff₀ hp]
  nlinarith [sq_nonneg q, mul_nonneg (sq_nonneg q) (by linarith : (0:ℝ) ≤ 1 - 2 * q)]

theorem neg_log_one_sub_le_quad {q : ℝ} (hq : q ≤ 1 / 2) :
    -Real.log (1 - q) ≤ q + 2 * q ^ 2 :=
  (neg_log_one_sub_le (by linarith)).trans (div_one_sub_le hq)

/-- b = (1-q)^t ≥ exp(C₀-1)/N。 -/
theorem b_lower {n q C₀ : ℝ} {t : ℕ} (hn : 0 < n) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2)
    (hqn : q * n ≤ 1) (h2 : 2 * Real.log n / n ≤ 1) (hC : 0 ≤ C₀)
    (hlog : C₀ ≤ Real.log n) (ht : (t : ℝ) * q ≤ Real.log n - C₀) :
    Real.exp (C₀ - 1) / n ≤ (1 - q) ^ t := by
  have hp : 0 < 1 - q := by linarith
  have hlogn : 0 ≤ Real.log n := hC.trans hlog
  have hq1 : q ≤ 1 / n := by rw [le_div_iff₀ hn]; exact hqn
  have h2' : 2 * Real.log n ≤ n := by rwa [div_le_iff₀ hn, one_mul] at h2
  -- 2 q log n ≤ 1
  have hql : 2 * q * Real.log n ≤ 1 := by
    have : q * n * (2 * Real.log n) ≤ 1 * n := by
      calc q * n * (2 * Real.log n) ≤ 1 * (2 * Real.log n) :=
            mul_le_mul_of_nonneg_right hqn (by linarith)
        _ ≤ 1 * n := by linarith
    have : (2 * q * Real.log n) * n ≤ 1 * n := by linarith
    exact le_of_mul_le_mul_right this hn
  have htq : 0 ≤ (t : ℝ) * q := mul_nonneg (Nat.cast_nonneg t) hq0
  have hlb : -((t : ℝ) * (q + 2 * q ^ 2)) ≤ Real.log ((1 - q) ^ t) := by
    rw [Real.log_pow]
    have := neg_log_one_sub_le_quad hq
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  have hkey : C₀ - 1 - Real.log n ≤ Real.log ((1 - q) ^ t) := by
    have e : (t : ℝ) * (q + 2 * q ^ 2) = t * q + 2 * q * (t * q) := by ring
    have h3 : 2 * q * ((t : ℝ) * q) ≤ 2 * q * Real.log n := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      linarith
    linarith
  have hbpos : 0 < (1 - q) ^ t := pow_pos hp t
  calc Real.exp (C₀ - 1) / n = Real.exp (C₀ - 1 - Real.log n) := by
        rw [Real.exp_sub (C₀ - 1), Real.exp_log hn]
    _ ≤ Real.exp (Real.log ((1 - q) ^ t)) := Real.exp_le_exp.2 hkey
    _ = (1 - q) ^ t := Real.exp_log hbpos

/-! ### r の評価 -/

theorem r_le {n q : ℝ} (hn : 0 < n) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 4) (hqn : q * n ≤ 1) :
    1 - 2 * q + q / n + 3 * q ^ 2 ≤ (1 - q) ^ 2 * (1 + 6 * q / n) := by
  have hq1 : q ^ 2 ≤ q / n := by
    rw [le_div_iff₀ hn]; nlinarith
  have hs : (9 : ℝ) / 16 ≤ (1 - q) ^ 2 := by nlinarith
  have hqn' : 0 ≤ q / n := div_nonneg hq0 hn.le
  have : (1 - q) ^ 2 * (1 + 6 * q / n) = (1 - q) ^ 2 + 6 * (q / n) * (1 - q) ^ 2 := by ring
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left hs hqn']

theorem r_nonneg {n q : ℝ} (hn : 0 < n) (hq0 : 0 ≤ q) :
    0 ≤ 1 - 2 * q + q / n + 3 * q ^ 2 := by
  have : 0 ≤ q / n := div_nonneg hq0 hn.le
  nlinarith [sq_nonneg (1 - q), sq_nonneg q]

/-- (r/(1-q)²)^t ≤ exp(6 log N / N)。 -/
theorem ratio_pow_le {n q : ℝ} {t : ℕ} (hn : 0 < n) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 4)
    (hqn : q * n ≤ 1) (ht : (t : ℝ) * q ≤ Real.log n) :
    ((1 - 2 * q + q / n + 3 * q ^ 2) / (1 - q) ^ 2) ^ t ≤
      Real.exp (6 * Real.log n / n) := by
  have hp2 : 0 < (1 - q) ^ 2 := pow_pos (by linarith) 2
  have h1 : (1 - 2 * q + q / n + 3 * q ^ 2) / (1 - q) ^ 2 ≤ 1 + 6 * q / n := by
    rw [div_le_iff₀ hp2]; linarith [r_le hn hq0 hq hqn]
  have h0 : 0 ≤ (1 - 2 * q + q / n + 3 * q ^ 2) / (1 - q) ^ 2 :=
    div_nonneg (r_nonneg hn hq0) hp2.le
  have h2 : 1 + 6 * q / n ≤ Real.exp (6 * q / n) := by
    linarith [Real.add_one_le_exp (6 * q / n)]
  calc ((1 - 2 * q + q / n + 3 * q ^ 2) / (1 - q) ^ 2) ^ t
      ≤ (Real.exp (6 * q / n)) ^ t := pow_le_pow_left₀ h0 (h1.trans h2) t
    _ = Real.exp (t * (6 * q / n)) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (6 * Real.log n / n) := by
        apply Real.exp_le_exp.2
        have : (t : ℝ) * (6 * q / n) = 6 * (t * q) / n := by ring
        rw [this]
        apply div_le_div_of_nonneg_right _ hn.le
        linarith

/-! ### 二次モーメントの代数 -/

/-- ΣC ≤ μ + m(m-1)ρ, μ = m b なら (ΣC - μ²)/μ² ≤ 1/μ + (ρ/b² - 1)。 -/
theorem second_moment_bound {S m b ρ : ℝ} (hm : 0 < m) (hb : 0 < b) (hρ : 0 ≤ ρ)
    (hS : S ≤ m * b + m * (m - 1) * ρ) :
    (S - (m * b) ^ 2) / (m * b) ^ 2 ≤ 1 / (m * b) + (ρ / b ^ 2 - 1) := by
  have hμ : 0 < m * b := mul_pos hm hb
  have h1 : m * (m - 1) * ρ ≤ m ^ 2 * ρ := by nlinarith
  have e : 1 / (m * b) + (ρ / b ^ 2 - 1) =
      (m * b + m ^ 2 * ρ - (m * b) ^ 2) / (m * b) ^ 2 := by
    field_simp; ring
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem div_sq_pow (r q : ℝ) (t : ℕ) : r ^ t / ((1 - q) ^ t) ^ 2 = (r / (1 - q) ^ 2) ^ t := by
  rw [div_pow, ← pow_mul, ← pow_mul, mul_comm t 2]

/-! ### μ と誤差 -/

theorem mu_lower {n m b D C₀ : ℝ} (hn : 0 < n) (hD : 0 < D) (hm : n / D ≤ m)
    (hb : Real.exp (C₀ - 1) / n ≤ b) : Real.exp (C₀ - 1) / D ≤ m * b := by
  have hb0 : 0 ≤ b := le_trans (by positivity) hb
  calc Real.exp (C₀ - 1) / D = (n / D) * (Real.exp (C₀ - 1) / n) := by
        field_simp; ring
    _ ≤ m * b := mul_le_mul hm hb (by positivity) (le_trans (by positivity) hm)

theorem err_le {μ D C₀ η : ℝ} (hD : 0 < D) (hμ : Real.exp (C₀ - 1) / D ≤ μ)
    (hC : (4 + 4 * D ^ 3) * D * Real.exp (1 - C₀) ≤ η / 3) :
    (4 + 4 * D ^ 3) / μ ≤ η / 3 := by
  have he : 0 < Real.exp (C₀ - 1) / D := by positivity
  have hμ0 : 0 < μ := he.trans_le hμ
  have h1 : 1 / μ ≤ D * Real.exp (1 - C₀) := by
    have : 1 / μ ≤ 1 / (Real.exp (C₀ - 1) / D) := one_div_le_one_div_of_le he hμ
    have e : 1 / (Real.exp (C₀ - 1) / D) = D * Real.exp (1 - C₀) := by
      rw [one_div_div, show (1 : ℝ) - C₀ = -(C₀ - 1) by ring, Real.exp_neg]
      field_simp
    linarith
  have hK : 0 ≤ 4 + 4 * D ^ 3 := by positivity
  calc (4 + 4 * D ^ 3) / μ = (4 + 4 * D ^ 3) * (1 / μ) := by ring
    _ ≤ (4 + 4 * D ^ 3) * (D * Real.exp (1 - C₀)) := mul_le_mul_of_nonneg_left h1 hK
    _ = (4 + 4 * D ^ 3) * D * Real.exp (1 - C₀) := by ring
    _ ≤ η / 3 := hC

theorem one_sub_two_thirds_gt {ε : ℝ} (hε : ε < 1) : ε < 1 - 2 * (1 - ε) / 3 := by
  linarith

/-! ### C₀ と閾値の選択 -/

theorem exists_C₀ (D : ℝ) (hD : 0 ≤ D) {η : ℝ} (hη : 0 < η) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ (4 + 4 * D ^ 3) * D * Real.exp (1 - C₀) ≤ η / 3 := by
  set K := (4 + 4 * D ^ 3) * D with hK
  have hK0 : 0 ≤ K := by positivity
  have hK1 : 0 < K + 1 := by linarith
  have ha : 0 < η / (3 * (K + 1)) := by positivity
  refine ⟨max 0 (1 - Real.log (η / (3 * (K + 1)))), le_max_left _ _, ?_⟩
  have h1 : Real.exp (1 - max 0 (1 - Real.log (η / (3 * (K + 1))))) ≤ η / (3 * (K + 1)) := by
    calc Real.exp (1 - max 0 (1 - Real.log (η / (3 * (K + 1)))))
        ≤ Real.exp (Real.log (η / (3 * (K + 1)))) := by
          apply Real.exp_le_exp.2
          linarith [le_max_right 0 (1 - Real.log (η / (3 * (K + 1))))]
      _ = η / (3 * (K + 1)) := Real.exp_log ha
  have h2 : 0 ≤ Real.exp (1 - max 0 (1 - Real.log (η / (3 * (K + 1))))) := (Real.exp_pos _).le
  calc K * Real.exp (1 - max 0 (1 - Real.log (η / (3 * (K + 1)))))
      ≤ (K + 1) * Real.exp (1 - max 0 (1 - Real.log (η / (3 * (K + 1))))) := by nlinarith
    _ ≤ (K + 1) * (η / (3 * (K + 1))) := mul_le_mul_of_nonneg_left h1 hK1.le
    _ = η / 3 := by field_simp; ring

theorem tendsto_log_div_self : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

/-- 閾値: 十分大きい N で log N ≥ C₀、2 log N/N ≤ 1、4(exp(6 log N/N) − 1) ≤ η/3。 -/
theorem exists_threshold (C₀ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      0 < (N : ℝ) ∧ C₀ ≤ Real.log N ∧ 2 * Real.log N / N ≤ 1 ∧
        4 * (Real.exp (6 * Real.log N / N) - 1) ≤ η / 3 := by
  have hnat : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hg : Tendsto (fun N : ℕ => Real.log N / N) atTop (𝓝 0) :=
    tendsto_log_div_self.comp hnat
  have hA : ∀ᶠ N : ℕ in atTop, 0 < (N : ℝ) := hnat.eventually (eventually_gt_atTop 0)
  have hB : ∀ᶠ N : ℕ in atTop, C₀ ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp hnat).eventually (eventually_ge_atTop C₀)
  have hC : ∀ᶠ N : ℕ in atTop, Real.log N / N < 1 / 2 :=
    hg.eventually (gt_mem_nhds (by norm_num))
  have hcont : Tendsto (fun N : ℕ => 4 * (Real.exp (6 * (Real.log N / N)) - 1)) atTop
      (𝓝 (4 * (Real.exp (6 * 0) - 1))) :=
    ((Real.continuous_exp.tendsto _).comp (hg.const_mul 6) |>.sub_const 1).const_mul 4
  simp only [mul_zero, Real.exp_zero, sub_self] at hcont
  have hD : ∀ᶠ N : ℕ in atTop, 4 * (Real.exp (6 * (Real.log N / N)) - 1) < η / 3 :=
    hcont.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hA.and (hB.and (hC.and hD)))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hN₀ N hN
  refine ⟨h1, h2, ?_, ?_⟩
  · have : 2 * Real.log N / N = 2 * (Real.log N / N) := by ring
    rw [this]; linarith
  · have : 6 * Real.log N / N = 6 * (Real.log N / N) := by ring
    rw [this]; linarith

/-- ε から C₀ と閾値を選ぶ。D は自然数、0 < ε < 1。 -/
theorem exists_C₀_threshold (D : ℕ) {ε : ℝ} (hε : ε < 1) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      (4 + 4 * (D : ℝ) ^ 3) * D * Real.exp (1 - C₀) ≤ (1 - ε) / 3 ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        0 < (N : ℝ) ∧ C₀ ≤ Real.log N ∧ 2 * Real.log N / N ≤ 1 ∧
          4 * (Real.exp (6 * Real.log N / N) - 1) ≤ (1 - ε) / 3 := by
  have hη : 0 < 1 - ε := by linarith
  obtain ⟨C₀, hC₀, hC⟩ := exists_C₀ (D : ℝ) (Nat.cast_nonneg D) hη
  exact ⟨C₀, hC₀, hC, exists_threshold C₀ hη⟩

/-! ### まとめ -/

/-- 選んだ C₀ と閾値の下で、t = ⌊L(log N − C₀)⌋₊ について
観測事象の誤差の和が 2η/3 以下、かつ L(log N − C₀) < t + 1。 -/
theorem numeric_bound {n q L D m C₀ η : ℝ} (hn : 0 < n) (hq0 : 0 < q) (hq : q ≤ 1 / 4)
    (hqn : q * n ≤ 1) (hLq : L * q = 1) (hD : 0 < D) (hm : n / D ≤ m) (hC₀ : 0 ≤ C₀)
    (hC : (4 + 4 * D ^ 3) * D * Real.exp (1 - C₀) ≤ η / 3)
    (hlog : C₀ ≤ Real.log n) (h2 : 2 * Real.log n / n ≤ 1)
    (hexp : 4 * (Real.exp (6 * Real.log n / n) - 1) ≤ η / 3) :
    let t := ⌊L * (Real.log n - C₀)⌋₊
    let b := (1 - q) ^ t
    let r := 1 - 2 * q + q / n + 3 * q ^ 2
    Real.exp (C₀ - 1) / n ≤ b ∧ Real.exp (C₀ - 1) / D ≤ m * b ∧
      (r / (1 - q) ^ 2) ^ t ≤ Real.exp (6 * Real.log n / n) ∧
      4 / (m * b) + 4 * D ^ 3 / (m * b) + 4 * ((r / (1 - q) ^ 2) ^ t - 1) ≤ 2 * η / 3 ∧
      L * (Real.log n - C₀) < (t : ℝ) + 1 := by
  intro t b r
  have hx : 0 ≤ Real.log n - C₀ := by linarith
  have ht : (t : ℝ) * q ≤ Real.log n - C₀ := floor_mul_le hLq hq0 hx
  have hb : Real.exp (C₀ - 1) / n ≤ b :=
    b_lower hn hq0.le (by linarith) hqn h2 hC₀ hlog ht
  have hμ : Real.exp (C₀ - 1) / D ≤ m * b := mu_lower hn hD hm hb
  have hρ : (r / (1 - q) ^ 2) ^ t ≤ Real.exp (6 * Real.log n / n) :=
    ratio_pow_le hn hq0.le hq hqn (by linarith)
  have herr := err_le hD hμ hC
  refine ⟨hb, hμ, hρ, ?_, Nat.lt_floor_add_one _⟩
  have e : 4 / (m * b) + 4 * D ^ 3 / (m * b) = (4 + 4 * D ^ 3) / (m * b) := by ring
  rw [e]
  have : 4 * ((r / (1 - q) ^ 2) ^ t - 1) ≤ η / 3 := by
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right hρ 1) (by norm_num : (0:ℝ) ≤ 4)
    linarith
  linarith

end DG.Q1
