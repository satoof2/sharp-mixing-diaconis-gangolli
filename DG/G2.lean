import DG.Core
import Mathlib.Algebra.Order.Floor.Semiring

noncomputable section
open scoped BigOperators
open Finset

namespace DG.G2

/-- `Σ_{j<n+2} j a_j z^j ≤ C (z+z²) Σ_{j<n+2} a_j z^j` from the flow recursion,
with the `j = 1` case (`a₋₁ = 0`) given separately. -/
theorem weighted_le (a : ℕ → ℝ) (C z : ℝ) (ha : ∀ j, 0 ≤ a j) (hC : 0 ≤ C)
    (hz : 1 ≤ z) (h1 : a 1 ≤ C * a 0)
    (h2 : ∀ j : ℕ, ((j : ℝ) + 2) * a (j + 2) ≤ C * (a (j + 1) + a j)) (n : ℕ) :
    ∑ j ∈ range (n + 2), (j : ℝ) * a j * z ^ j
      ≤ C * (z + z ^ 2) * ∑ j ∈ range (n + 2), a j * z ^ j := by
  have hz0 : (0 : ℝ) ≤ z := le_trans zero_le_one hz
  have hL : ∑ j ∈ range (n + 2), (j : ℝ) * a j * z ^ j
      = a 1 * z + ∑ j ∈ range n, ((j : ℝ) + 2) * a (j + 2) * z ^ (j + 2) := by
    rw [sum_range_succ', sum_range_succ']
    have e : ∀ j : ℕ, ((j + 1 + 1 : ℕ) : ℝ) * a (j + 1 + 1) * z ^ (j + 1 + 1)
        = ((j : ℝ) + 2) * a (j + 2) * z ^ (j + 2) := by
      intro j; push_cast; ring
    simp only [e]
    simp; ring
  have hGP : ∑ j ∈ range (n + 2), a j * z ^ j
      = (a 0 + ∑ j ∈ range n, a (j + 1) * z ^ (j + 1)) + a (n + 1) * z ^ (n + 1) := by
    rw [sum_range_succ, sum_range_succ']
    simp; ring
  have hGQ : ∑ j ∈ range (n + 2), a j * z ^ j
      = ∑ j ∈ range n, a j * z ^ j + a n * z ^ n + a (n + 1) * z ^ (n + 1) := by
    rw [sum_range_succ, sum_range_succ]
  have hR : ∑ j ∈ range n, ((j : ℝ) + 2) * a (j + 2) * z ^ (j + 2)
      ≤ C * z * ∑ j ∈ range n, a (j + 1) * z ^ (j + 1)
        + C * z ^ 2 * ∑ j ∈ range n, a j * z ^ j := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have := mul_le_mul_of_nonneg_right (h2 j) (pow_nonneg hz0 (j + 2))
    calc ((j : ℝ) + 2) * a (j + 2) * z ^ (j + 2)
        ≤ C * (a (j + 1) + a j) * z ^ (j + 2) := this
      _ = C * z * (a (j + 1) * z ^ (j + 1)) + C * z ^ 2 * (a j * z ^ j) := by ring
  have hn1 : 0 ≤ a (n + 1) * z ^ (n + 1) := mul_nonneg (ha _) (pow_nonneg hz0 _)
  have hn0 : 0 ≤ a n * z ^ n := mul_nonneg (ha _) (pow_nonneg hz0 _)
  have hCz : 0 ≤ C * z := mul_nonneg hC hz0
  have hCz2 : 0 ≤ C * z ^ 2 := mul_nonneg hC (pow_nonneg hz0 2)
  set G := ∑ j ∈ range (n + 2), a j * z ^ j
  set P := ∑ j ∈ range n, a (j + 1) * z ^ (j + 1)
  set Q := ∑ j ∈ range n, a j * z ^ j
  have hP : a 0 + P ≤ G := by rw [hGP]; linarith
  have hQ : Q ≤ G := by rw [hGQ]; linarith
  have h1z : a 1 * z ≤ C * z * a 0 := by
    have := mul_le_mul_of_nonneg_right h1 hz0; linarith
  have hA : C * z * (a 0 + P) ≤ C * z * G := mul_le_mul_of_nonneg_left hP hCz
  have hB : C * z ^ 2 * Q ≤ C * z ^ 2 * G := mul_le_mul_of_nonneg_left hQ hCz2
  rw [hL]
  nlinarith

/-- Exponential moment bound: for a finitely supported nonnegative sequence with total
mass one satisfying the flow recursion, `Σ a_j z^j ≤ 2 z^b` for every integer
`b > 2 C (z + z²)`; the bound does not depend on the support bound `K`. -/
theorem moment_le (a : ℕ → ℝ) (C z : ℝ) (K b : ℕ) (ha : ∀ j, 0 ≤ a j) (hC : 0 ≤ C)
    (hz : 1 ≤ z) (h1 : a 1 ≤ C * a 0)
    (h2 : ∀ j : ℕ, ((j : ℝ) + 2) * a (j + 2) ≤ C * (a (j + 1) + a j))
    (hsupp : ∀ j, K ≤ j → a j = 0) (hsum : ∑ j ∈ range K, a j = 1)
    (hb : 2 * C * (z + z ^ 2) < b) :
    ∑ j ∈ range K, a j * z ^ j ≤ 2 * z ^ b := by
  have hz0 : (0 : ℝ) ≤ z := le_trans zero_le_one hz
  have hK0 : a K = 0 := hsupp K le_rfl
  have hK1 : a (K + 1) = 0 := hsupp (K + 1) (Nat.le_succ K)
  have hW := weighted_le a C z ha hC hz h1 h2 K
  rw [sum_range_succ, sum_range_succ, sum_range_succ (fun j => a j * z ^ j),
    sum_range_succ (fun j => a j * z ^ j), hK0, hK1] at hW
  simp only [mul_zero, zero_mul, add_zero] at hW
  set G := ∑ j ∈ range K, a j * z ^ j
  set F := ∑ j ∈ range K, (j : ℝ) * a j * z ^ j
  have hpt : ∀ j : ℕ, (b : ℝ) * (a j * z ^ j) ≤ (b : ℝ) * z ^ b * a j + (j : ℝ) * a j * z ^ j := by
    intro j
    have hj0 : 0 ≤ (j : ℝ) * a j * z ^ j :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha j)) (pow_nonneg hz0 _)
    have hb0 : 0 ≤ (b : ℝ) * z ^ b * a j :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz0 _)) (ha j)
    by_cases hj : j < b
    · have hzp : z ^ j ≤ z ^ b := pow_le_pow_right₀ hz hj.le
      have : (b : ℝ) * (a j * z ^ j) ≤ (b : ℝ) * z ^ b * a j := by
        have := mul_le_mul_of_nonneg_left hzp (mul_nonneg (Nat.cast_nonneg b) (ha j))
        linarith
      linarith
    · have hbj : (b : ℝ) ≤ j := by exact_mod_cast Nat.le_of_not_lt hj
      have := mul_le_mul_of_nonneg_right hbj (mul_nonneg (ha j) (pow_nonneg hz0 j))
      linarith
  have hsumpt : (b : ℝ) * G ≤ (b : ℝ) * z ^ b * ∑ j ∈ range K, a j + F := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum (fun j _ => hpt j)
  rw [hsum, mul_one] at hsumpt
  have hG0 : 0 ≤ G := sum_nonneg (fun j _ => mul_nonneg (ha j) (pow_nonneg hz0 j))
  have hc0 : 0 ≤ C * (z + z ^ 2) := mul_nonneg hC (by positivity)
  have hbpos : (0 : ℝ) < b := by linarith
  have key : (b : ℝ) / 2 * G ≤ (b : ℝ) * z ^ b := by
    have : (b : ℝ) / 2 * G ≤ ((b : ℝ) - C * (z + z ^ 2)) * G :=
      mul_le_mul_of_nonneg_right (by linarith) hG0
    nlinarith
  have := mul_le_mul_of_nonneg_left key (le_of_lt (inv_pos.mpr hbpos))
  have hb' : (b : ℝ)⁻¹ * ((b : ℝ) / 2 * G) = G / 2 := by field_simp
  have hb'' : (b : ℝ)⁻¹ * ((b : ℝ) * z ^ b) = z ^ b := by field_simp
  rw [hb', hb''] at this
  linarith

/-- The explicit exponent `b = ⌊2 C (z + z²)⌋₊ + 1`. -/
theorem moment_le_floor (a : ℕ → ℝ) (C z : ℝ) (K : ℕ) (ha : ∀ j, 0 ≤ a j) (hC : 0 ≤ C)
    (hz : 1 ≤ z) (h1 : a 1 ≤ C * a 0)
    (h2 : ∀ j : ℕ, ((j : ℝ) + 2) * a (j + 2) ≤ C * (a (j + 1) + a j))
    (hsupp : ∀ j, K ≤ j → a j = 0) (hsum : ∑ j ∈ range K, a j = 1) :
    ∑ j ∈ range K, a j * z ^ j ≤ 2 * z ^ (⌊2 * C * (z + z ^ 2)⌋₊ + 1) := by
  apply moment_le a C z K _ ha hC hz h1 h2 hsupp hsum
  push_cast
  exact Nat.lt_floor_add_one _

/-- The same bound with the recursion indexed as `j a_j ≤ C (a_{j-1} + a_{j-2})`, `j ≥ 2`. -/
theorem moment_le_of_rec (a : ℕ → ℝ) (C z : ℝ) (K b : ℕ) (ha : ∀ j, 0 ≤ a j) (hC : 0 ≤ C)
    (hz : 1 ≤ z) (h1 : a 1 ≤ C * a 0)
    (h2 : ∀ j : ℕ, 2 ≤ j → (j : ℝ) * a j ≤ C * (a (j - 1) + a (j - 2)))
    (hsupp : ∀ j, K ≤ j → a j = 0) (hsum : ∑ j ∈ range K, a j = 1)
    (hb : 2 * C * (z + z ^ 2) < b) :
    ∑ j ∈ range K, a j * z ^ j ≤ 2 * z ^ b := by
  apply moment_le a C z K b ha hC hz h1 _ hsupp hsum hb
  intro j
  have := h2 (j + 2) (by omega)
  simpa [Nat.add_sub_cancel] using this

end DG.G2
