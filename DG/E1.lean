import DG.Core
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace DG.E1
open Matrix Finset
noncomputable section
abbrev applyKernel {Ω : Type*} [Fintype Ω] := @DG.act Ω _
def mean {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) := (∑ x, f x) / Fintype.card Ω
def inner {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) := mean (fun x => f x * g x)
def IsReversibleUniform {Ω : Type*} (P : Kernel Ω) := ∀ x y, P x y = P y x
structure MarkovData {Ω : Type*} [Fintype Ω] (P : Kernel Ω) : Prop where
  nonneg : ∀ x y, 0 ≤ P x y
  row_sum : ∀ x, ∑ y, P x y = 1
variable {Ω : Type*} [Fintype Ω]

theorem applyKernel_eq_mulVec (P : Kernel Ω) (f : Ω → ℝ) :
    applyKernel P f = Matrix.of P *ᵥ f := rfl

theorem applyKernel_add (P : Kernel Ω) (f g : Ω → ℝ) :
    applyKernel P (f + g) = applyKernel P f + applyKernel P g := by
  simp [applyKernel_eq_mulVec, mulVec_add]

theorem applyKernel_sub (P : Kernel Ω) (f g : Ω → ℝ) :
    applyKernel P (f - g) = applyKernel P f - applyKernel P g := by
  simp [applyKernel_eq_mulVec, mulVec_sub]

theorem applyKernel_smul (P : Kernel Ω) (c : ℝ) (f : Ω → ℝ) :
    applyKernel P (c • f) = c • applyKernel P f := by
  simp [applyKernel_eq_mulVec, mulVec_smul]

theorem mean_eq_dot (f : Ω → ℝ) :
    mean f = ((fun _ => (1 : ℝ)) ⬝ᵥ f) / Fintype.card Ω := by
  simp [mean, dotProduct]

theorem inner_eq_dot (f g : Ω → ℝ) : inner f g = (f ⬝ᵥ g) / Fintype.card Ω := by
  simp [inner, mean, dotProduct]

theorem mean_eq_zero_iff [Nonempty Ω] (f : Ω → ℝ) :
    mean f = 0 ↔ (fun _ => (1 : ℝ)) ⬝ᵥ f = 0 := by
  have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mean_eq_dot, div_eq_zero_iff]
  tauto

/-- Symmetry moves the kernel across the counting dot product. -/
theorem dot_applyKernel (P : Kernel Ω) (hS : IsReversibleUniform P) (f g : Ω → ℝ) :
    f ⬝ᵥ applyKernel P g = applyKernel P f ⬝ᵥ g := by
  simp only [dotProduct, applyKernel, DG.act, DG.E, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [hS y x]; ring

theorem col_sum (P : Kernel Ω) (hM : MarkovData P) (hS : IsReversibleUniform P) (y : Ω) :
    ∑ x, P x y = 1 := by
  simpa [hS _ y] using hM.row_sum y

theorem applyKernel_const (P : Kernel Ω) (hM : MarkovData P) (c : ℝ) :
    applyKernel P (fun _ => c) = fun _ => c := by
  funext x
  simp [applyKernel, DG.act, DG.E, ← Finset.sum_mul, hM.row_sum x]

/-- Constants are preserved, so the mean is preserved. -/
theorem ones_dot_applyKernel (P : Kernel Ω) (hM : MarkovData P) (hS : IsReversibleUniform P)
    (f : Ω → ℝ) : (fun _ => (1 : ℝ)) ⬝ᵥ applyKernel P f = (fun _ => (1 : ℝ)) ⬝ᵥ f := by
  rw [dot_applyKernel P hS, applyKernel_const P hM]

private theorem weighted_sq_sum (P : Kernel Ω) (hM : MarkovData P) (hS : IsReversibleUniform P)
    (f : Ω → ℝ) : ∑ x, ∑ y, P x y * f x ^ 2 = f ⬝ᵥ f ∧
      ∑ x, ∑ y, P x y * f y ^ 2 = f ⬝ᵥ f := by
  constructor
  · simp only [← Finset.sum_mul, dotProduct, hM.row_sum, one_mul, sq]
  · rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, dotProduct, col_sum P hM hS, one_mul, sq]

theorem dot_applyKernel_eq_sum (P : Kernel Ω) (f : Ω → ℝ) :
    f ⬝ᵥ applyKernel P f = ∑ x, ∑ y, P x y * (f x * f y) := by
  simp only [dotProduct, applyKernel, DG.act, DG.E, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- Dirichlet form identity. -/
theorem sum_sq_sub (P : Kernel Ω) (hM : MarkovData P) (hS : IsReversibleUniform P)
    (f : Ω → ℝ) : ∑ x, ∑ y, P x y * (f x - f y) ^ 2 =
      2 * (f ⬝ᵥ f - f ⬝ᵥ applyKernel P f) := by
  obtain ⟨h1, h2⟩ := weighted_sq_sum P hM hS f
  have : ∀ x y, P x y * (f x - f y) ^ 2 =
      P x y * f x ^ 2 + P x y * f y ^ 2 - 2 * (P x y * (f x * f y)) := fun x y => by ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2,
    dot_applyKernel_eq_sum]
  ring

theorem sum_sq_add (P : Kernel Ω) (hM : MarkovData P) (hS : IsReversibleUniform P)
    (f : Ω → ℝ) : ∑ x, ∑ y, P x y * (f x + f y) ^ 2 =
      2 * (f ⬝ᵥ f + f ⬝ᵥ applyKernel P f) := by
  obtain ⟨h1, h2⟩ := weighted_sq_sum P hM hS f
  have : ∀ x y, P x y * (f x + f y) ^ 2 =
      P x y * f x ^ 2 + P x y * f y ^ 2 + 2 * (P x y * (f x * f y)) := fun x y => by ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, dot_applyKernel_eq_sum]
  ring

theorem dot_applyKernel_le (P : Kernel Ω) (hM : MarkovData P) (hS : IsReversibleUniform P)
    (f : Ω → ℝ) : f ⬝ᵥ applyKernel P f ≤ f ⬝ᵥ f := by
  have h := sum_sq_sub P hM hS f
  have : 0 ≤ ∑ x, ∑ y, P x y * (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (hM.nonneg x y) (sq_nonneg _)
  linarith

/-- A lazy symmetric Markov kernel is positive semidefinite. -/
theorem dot_applyKernel_nonneg_of_lazy [DecidableEq Ω] (P : Kernel Ω) (hM : MarkovData P)
    (hS : IsReversibleUniform P) (hL : ∀ x, 1 / 2 ≤ P x x) (f : Ω → ℝ) :
    0 ≤ f ⬝ᵥ applyKernel P f := by
  set K : Kernel Ω := fun x y => 2 * P x y - if x = y then 1 else 0
  have hKn : ∀ x y, 0 ≤ K x y := by
    intro x y
    by_cases h : x = y
    · subst h; simp [K]; linarith [hL x]
    · simp [K, h]; linarith [hM.nonneg x y]
  have hKM : MarkovData K := ⟨hKn, fun x => by
    simp [K, Finset.sum_sub_distrib, ← Finset.mul_sum, hM.row_sum x]; norm_num⟩
  have hKS : IsReversibleUniform K := fun x y => by
    simp only [K, hS x y]; by_cases h : x = y <;> simp [h, eq_comm]
  have hKf : applyKernel K f = (2 : ℝ) • applyKernel P f - f := by
    funext x
    simp only [K, applyKernel, DG.act, DG.E, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h := sum_sq_add K hKM hKS f
  have hnn : 0 ≤ ∑ x, ∑ y, K x y * (f x + f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (hKn x y) (sq_nonneg _)
  rw [hKf, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
  linarith

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- An orthonormal eigenbasis of the kernel `P` (counting dot product). -/
structure EigenData (P : Kernel Ω) where
  vec : Ω → Ω → ℝ
  val : Ω → ℝ
  orthonormal : ∀ i j, vec i ⬝ᵥ vec j = if i = j then 1 else 0
  eigen : ∀ i, applyKernel P (vec i) = val i • vec i
  complete : ∀ f : Ω → ℝ, f = ∑ i, (vec i ⬝ᵥ f) • vec i

/-- Second largest value counted with multiplicity: the largest `min (μ i) (μ j)` over
distinct indices. Equals `0` by convention when `Ω` has fewer than two points. -/
def secondLargest (μ : Ω → ℝ) : ℝ :=
  if h : (Finset.univ : Finset Ω).offDiag.Nonempty then
    (Finset.univ : Finset Ω).offDiag.sup' h (fun p => min (μ p.1) (μ p.2))
  else 0

theorem offDiag_nonempty [Nontrivial Ω] : (Finset.univ : Finset Ω).offDiag.Nonempty := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Ω
  exact ⟨(x, y), by simp [Finset.mem_offDiag, hxy]⟩

theorem min_le_secondLargest (μ : Ω → ℝ) {i j : Ω} (hij : i ≠ j) :
    min (μ i) (μ j) ≤ secondLargest μ := by
  have hm : (i, j) ∈ (Finset.univ : Finset Ω).offDiag := by simp [Finset.mem_offDiag, hij]
  have h : (Finset.univ : Finset Ω).offDiag.Nonempty := ⟨_, hm⟩
  rw [secondLargest, dif_pos h]
  exact Finset.le_sup' (fun p : Ω × Ω => min (μ p.1) (μ p.2)) hm

theorem exists_secondLargest [Nontrivial Ω] (μ : Ω → ℝ) :
    ∃ i j, i ≠ j ∧ secondLargest μ = min (μ i) (μ j) := by
  rw [secondLargest, dif_pos offDiag_nonempty]
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup' (offDiag_nonempty (Ω := Ω))
    (fun p : Ω × Ω => min (μ p.1) (μ p.2))
  exact ⟨p.1, p.2, (Finset.mem_offDiag.1 hp).2.2, he⟩

variable {P : Kernel Ω}

namespace EigenData
variable (E : EigenData P)

theorem sum_smul_dot (c : Ω → ℝ) (g : Ω → ℝ) :
    (∑ i, c i • E.vec i) ⬝ᵥ g = ∑ i, c i * (E.vec i ⬝ᵥ g) := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

/-- Parseval identity. -/
theorem parseval (f g : Ω → ℝ) :
    f ⬝ᵥ g = ∑ i, (E.vec i ⬝ᵥ f) * (E.vec i ⬝ᵥ g) := by
  conv_lhs => rw [E.complete f]
  rw [E.sum_smul_dot]

theorem vec_ne_zero (i : Ω) : E.vec i ≠ 0 := by
  intro h
  have := E.orthonormal i i
  simp [h] at this

theorem coeff_applyKernel (hS : IsReversibleUniform P) (f : Ω → ℝ) (i : Ω) :
    E.vec i ⬝ᵥ applyKernel P f = E.val i * (E.vec i ⬝ᵥ f) := by
  rw [dot_applyKernel P hS, E.eigen, smul_dotProduct, smul_eq_mul]

theorem val_eq_dot (i : Ω) : E.val i = E.vec i ⬝ᵥ applyKernel P (E.vec i) := by
  rw [E.eigen, dotProduct_smul, smul_eq_mul, E.orthonormal]; simp

theorem val_le_one (hM : MarkovData P) (hS : IsReversibleUniform P) (i : Ω) : E.val i ≤ 1 := by
  have h := dot_applyKernel_le P hM hS (E.vec i)
  rw [← E.val_eq_dot, E.orthonormal] at h
  simpa using h

theorem val_nonneg (hM : MarkovData P) (hS : IsReversibleUniform P)
    (hL : ∀ x, 1 / 2 ≤ P x x) (i : Ω) : 0 ≤ E.val i := by
  rw [E.val_eq_dot]; exact dot_applyKernel_nonneg_of_lazy P hM hS hL _

/-- Eigenvectors with eigenvalue different from one are orthogonal to constants. -/
theorem ones_coeff_eq_zero (hM : MarkovData P) (hS : IsReversibleUniform P) {i : Ω}
    (h : E.val i ≠ 1) : E.vec i ⬝ᵥ (fun _ => (1 : ℝ)) = 0 := by
  have h1 := E.coeff_applyKernel hS (fun _ => (1 : ℝ)) i
  rw [applyKernel_const P hM] at h1
  have : (1 - E.val i) * (E.vec i ⬝ᵥ fun _ => (1 : ℝ)) = 0 := by linarith
  rcases mul_eq_zero.1 this with h2 | h2
  · exact absurd (by linarith) h
  · exact h2

/-- The relevant second eigenvalue. -/
abbrev lam2 : ℝ := secondLargest E.val

theorem lam2_le_one [Nontrivial Ω] (hM : MarkovData P) (hS : IsReversibleUniform P) :
    E.lam2 ≤ 1 := by
  obtain ⟨i, j, _, h⟩ := exists_secondLargest E.val
  rw [lam2, h]; exact (min_le_left _ _).trans (E.val_le_one hM hS i)

theorem lam2_nonneg [Nontrivial Ω] (hM : MarkovData P)
    (hS : IsReversibleUniform P) (hL : ∀ x, 1 / 2 ≤ P x x) : 0 ≤ E.lam2 := by
  obtain ⟨i, j, _, h⟩ := exists_secondLargest E.val
  rw [lam2, h]; exact le_min (E.val_nonneg hM hS hL i) (E.val_nonneg hM hS hL j)

/-- A mean-zero vector only meets eigenvalues at most `lam2`. -/
theorem val_le_lam2 [Nonempty Ω] (hM : MarkovData P) (hS : IsReversibleUniform P)
    {f : Ω → ℝ} (hf : mean f = 0) {i : Ω} (hc : E.vec i ⬝ᵥ f ≠ 0) : E.val i ≤ E.lam2 := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image (Finset.univ : Finset Ω) E.val
    Finset.univ_nonempty
  by_cases hii : i = i0
  · subst hii
    by_contra hlt
    push_neg at hlt
    have hz : ∀ j, j ≠ i → E.vec j ⬝ᵥ (fun _ => (1 : ℝ)) = 0 := by
      intro j hj
      apply E.ones_coeff_eq_zero hM hS
      have h1 : E.val j ≤ E.lam2 := by
        have := min_le_secondLargest E.val hj.symm
        rwa [min_eq_right (hi0 j (Finset.mem_univ _))] at this
      have h2 := E.val_le_one hM hS i
      intro h3; linarith
    have hpar := E.parseval (fun _ => (1 : ℝ)) f
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hz j hj, zero_mul])
      (by simp), (mean_eq_zero_iff f).1 hf] at hpar
    have hi1 : E.vec i ⬝ᵥ (fun _ => (1 : ℝ)) = 0 := by
      rcases mul_eq_zero.1 hpar.symm with h | h
      · exact h
      · exact absurd h hc
    have hone := E.parseval (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hz j hj, zero_mul]) (by simp), hi1,
      zero_mul] at hone
    have : (0 : ℝ) < (fun _ : Ω => (1 : ℝ)) ⬝ᵥ (fun _ : Ω => (1 : ℝ)) := by
      have : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
      simpa [dotProduct] using this
    linarith
  · have := min_le_secondLargest E.val (Ne.symm hii)
    rwa [min_eq_right (hi0 i (Finset.mem_univ _))] at this

/-- Rayleigh bound on the orthogonal complement of constants. -/
theorem dot_applyKernel_le_lam2 [Nonempty Ω] (hM : MarkovData P) (hS : IsReversibleUniform P)
    {f : Ω → ℝ} (hf : mean f = 0) : f ⬝ᵥ applyKernel P f ≤ E.lam2 * (f ⬝ᵥ f) := by
  rw [E.parseval f (applyKernel P f), E.parseval f f, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [E.coeff_applyKernel hS]
  by_cases hc : E.vec i ⬝ᵥ f = 0
  · simp [hc]
  · have := E.val_le_lam2 hM hS hf hc
    nlinarith [sq_nonneg (E.vec i ⬝ᵥ f)]

private theorem two_eigvec [Nonempty Ω] {k l : Ω} (hkl : k ≠ l) (μ : ℝ)
    (hk : E.val k = μ) (hl : E.val l = μ) :
    ∃ g : Ω → ℝ, mean g = 0 ∧ g ≠ 0 ∧ applyKernel P g = μ • g := by
  set a := E.vec l ⬝ᵥ (fun _ => (1 : ℝ))
  set b := E.vec k ⬝ᵥ (fun _ => (1 : ℝ))
  by_cases hab : a = 0 ∧ b = 0
  · refine ⟨E.vec k, ?_, E.vec_ne_zero k, by rw [E.eigen, hk]⟩
    rw [mean_eq_zero_iff, dotProduct_comm]; exact hab.2
  · refine ⟨a • E.vec k - b • E.vec l, ?_, ?_, ?_⟩
    · rw [mean_eq_zero_iff, dotProduct_sub, dotProduct_smul, dotProduct_smul,
        dotProduct_comm _ (E.vec k), dotProduct_comm _ (E.vec l)]
      simp only [smul_eq_mul]; ring
    · intro h0
      have h := congrArg (fun g => g ⬝ᵥ g) h0
      simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, E.orthonormal, hkl, hkl.symm, if_true, if_false, zero_dotProduct] at h
      have : a ^ 2 + b ^ 2 = 0 := by nlinarith
      apply hab
      constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
    · rw [applyKernel_sub, applyKernel_smul, applyKernel_smul, E.eigen, E.eigen, hk, hl,
        smul_sub, smul_comm a μ, smul_comm b μ]

/-- The value `lam2` has an eigenvector orthogonal to constants. -/
theorem exists_eigvec_lam2 [Nontrivial Ω] (hM : MarkovData P) (hS : IsReversibleUniform P) :
    ∃ g : Ω → ℝ, mean g = 0 ∧ g ≠ 0 ∧ applyKernel P g = E.lam2 • g := by
  have : Nonempty Ω := inferInstance
  obtain ⟨i, j, hij, h⟩ := exists_secondLargest E.val
  -- choose `k` attaining the minimum and `l` the other index
  obtain ⟨k, l, hkl, hk, hlk⟩ : ∃ k l, k ≠ l ∧ E.val k = E.lam2 ∧ E.lam2 ≤ E.val l := by
    rcases le_total (E.val i) (E.val j) with hle | hle
    · exact ⟨i, j, hij, by rw [lam2, h, min_eq_left hle], by rw [lam2, h, min_eq_left hle]; exact hle⟩
    · exact ⟨j, i, hij.symm, by rw [lam2, h, min_eq_right hle],
        by rw [lam2, h, min_eq_right hle]; exact hle⟩
  by_cases h1 : E.val k = 1
  · have hl1 : E.val l = 1 := le_antisymm (E.val_le_one hM hS l) (by linarith)
    exact E.two_eigvec hkl E.lam2 hk (by linarith)
  · refine ⟨E.vec k, ?_, E.vec_ne_zero k, by rw [E.eigen, hk]⟩
    rw [mean_eq_zero_iff, dotProduct_comm]; exact E.ones_coeff_eq_zero hM hS h1



end EigenData

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {P : Kernel Ω}

omit [Fintype Ω] [DecidableEq Ω] in
theorem isHermitian_of (hS : IsReversibleUniform P) : (Matrix.of P).IsHermitian := by
  ext i j; simp [hS]; exact hS j i

/-- The orthonormal eigenbasis supplied by Mathlib's spectral theorem. -/
def eigenData (hS : IsReversibleUniform P) : EigenData P where
  vec i := ⇑((isHermitian_of hS).eigenvectorBasis i)
  val := (isHermitian_of hS).eigenvalues
  orthonormal i j := by
    have := (isHermitian_of hS).eigenvectorBasis.orthonormal
    rw [orthonormal_iff_ite] at this
    have h := this i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [dotProduct_comm] using h
  eigen i := (isHermitian_of hS).mulVec_eigenvectorBasis i
  complete f := by
    have h := (isHermitian_of hS).eigenvectorBasis.sum_repr' ((WithLp.equiv 2 _).symm f)
    have h2 := congrArg (WithLp.linearEquiv 2 ℝ (Ω → ℝ)) h
    rw [map_sum] at h2
    simp only [map_smul, EuclideanSpace.inner_eq_star_dotProduct] at h2
    change _ = f at h2
    conv_lhs => rw [← h2]
    apply Finset.sum_congr rfl
    intro i _
    change (f ⬝ᵥ _) • _ = _
    rw [dotProduct_comm]
    rfl


theorem mean_eq_E {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : mean f = E π f := by
  simp [mean, E, π, ← Finset.mul_sum, div_eq_mul_inv, mul_comm, Finset.sum_mul]

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nontrivial Ω] {P : Kernel Ω}

theorem second_isGreatest (hM : DG.IsMarkov P) (hS : ∀ x y, P x y = P y x) :
    IsGreatest (DG.meanZeroEigenvalues P) (secondLargest (isHermitian_of hS).eigenvalues) := by
  have hm : MarkovData P := ⟨fun x => (hM x).1, fun x => (hM x).2⟩
  constructor
  · obtain ⟨g, hg0, hg, he⟩ := (eigenData hS).exists_eigvec_lam2 hm hS
    exact ⟨g, hg, (mean_eq_E g) ▸ hg0, fun x => congrFun he x⟩
  · rintro v ⟨g, hg, hg0, he⟩
    have hh := (eigenData hS).dot_applyKernel_le_lam2 hm hS ((mean_eq_E g).trans hg0)
    have he' : applyKernel P g = v • g := funext he
    rw [he', dotProduct_smul, smul_eq_mul] at hh
    have hp : 0 < g ⬝ᵥ g := by
      have hn : g ⬝ᵥ g ≠ 0 := fun h => hg (dotProduct_self_eq_zero.1 h)
      exact lt_of_le_of_ne (Finset.sum_nonneg fun x _ => mul_self_nonneg (g x)) (Ne.symm hn)
    exact le_of_mul_le_mul_right hh hp

theorem lambdaTwo_eq_secondLargest (hM : DG.IsMarkov P) (hS : ∀ x y, P x y = P y x) :
    DG.lambdaTwo P = secondLargest (isHermitian_of hS).eigenvalues :=
  (second_isGreatest hM hS).csSup_eq

theorem lambdaTwo_isGreatest (hM : DG.IsMarkov P) (hS : ∀ x y, P x y = P y x) :
    IsGreatest (DG.meanZeroEigenvalues P) (DG.lambdaTwo P) := by
  rw [lambdaTwo_eq_secondLargest hM hS]
  exact second_isGreatest hM hS

theorem rayleigh (hM : DG.IsMarkov P) (hS : ∀ x y, P x y = P y x)
    {f : Ω → ℝ} (hf : E π f = 0) :
    f ⬝ᵥ act P f ≤ DG.lambdaTwo P * (f ⬝ᵥ f) := by
  rw [lambdaTwo_eq_secondLargest hM hS]
  exact (eigenData hS).dot_applyKernel_le_lam2
    ⟨fun x => (hM x).1, fun x => (hM x).2⟩ hS ((mean_eq_E f).trans hf)
end
end DG.E1
