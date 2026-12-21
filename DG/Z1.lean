import DG.Core
import DG.D1
import DG.M1
import DG.K2
import DG.U1
import DG.U2
import DG.U3
import DG.B2
import DG.B3
import DG.O1
import Mathlib.Tactic

noncomputable section
set_option linter.unusedSectionVars false
open scoped BigOperators

namespace DG.Z1
open DG

/-! ### Constants fixed before the kernel -/

/-- Common block constant `c = max (c₀(C, U), A log 4)` with `U = Uc M`. -/
def cZ (A C M : ℝ) : ℝ := max (K2.c0 C (M1.Uc M)) (A * Real.log 4)

/-- Relaxation coefficient `4 (c + 1)`. -/
def bRel (A C M : ℝ) : ℝ := 4 * (cZ A C M + 1)

/-- Common upper coefficient for relaxation and mixing. -/
def bZ (A C M : ℝ) : ℝ := max (bRel A C M) (U1.coef A (cZ A C M) (M1.δc M) M)

theorem cZ_nonneg {A C M : ℝ} (hA : 0 ≤ A) : 0 ≤ cZ A C M :=
  le_trans (mul_nonneg hA (Real.log_nonneg (by norm_num))) (le_max_right _ _)

theorem bZ_pos {A C M : ℝ} (hA : 0 ≤ A) : 0 < bZ A C M := by
  have := cZ_nonneg (C := C) (M := M) hA
  exact lt_of_lt_of_le (by unfold bRel; linarith) (le_max_left _ _)

theorem Uc_nonneg {M : ℝ} (hM : 0 ≤ M) : 0 ≤ M1.Uc M := by
  have h := M1.Uc_mul_δc hM
  have hδ := M1.δc_pos hM
  by_contra hc; push_neg at hc
  have : M1.Uc M * M1.δc M < 0 := mul_neg_of_neg_of_pos hc hδ
  linarith

/-! ### A general symmetric lazy kernel -/

section General
variable {α : Type*} [Fintype α] [DecidableEq α] {H : Kernel α}

theorem stationary_of_symm (hM : IsMarkov H) (hS : ∀ x y, H x y = H y x) (y : α) :
    ∑ x, π x * H x y = π y := by
  have h := D1.doubly_of_symm hM hS y
  simp only [π, ← Finset.mul_sum, h, mul_one]

theorem sBlock_ge {c L : ℝ} : c * L ≤ (U1.sBlock c L : ℝ) := Nat.le_ceil _

/-- The block of length `s = ⌈c L⌉` contracts, from decay and the weak variance bound. -/
theorem contracts [Nonempty α] (hM : IsMarkov H) (hS : ∀ x y, H x y = H y x)
    (hL : ∀ x, 1 / 2 ≤ H x x) {L A M C : ℝ} (hA : 0 < A) (hL1 : 1 ≤ L) (hM0 : 0 ≤ M)
    (hC : 1 ≤ C) (hdec : M1.Decay H L A M) (hW : K2.WeakVar H C L) :
    M1.Contracts H (M1.δc M) (U1.sBlock (cZ A C M) L) := by
  have hs := sBlock_ge (c := cZ A C M) (L := L)
  have hL0 : 0 ≤ L := by linarith
  have h1 : K2.c0 C (M1.Uc M) * L ≤ (U1.sBlock (cZ A C M) L : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0) hs
  have h2 : A * L * Real.log 4 ≤ (U1.sBlock (cZ A C M) L : ℝ) := by
    refine le_trans ?_ hs
    calc A * L * Real.log 4 = A * Real.log 4 * L := by ring
      _ ≤ cZ A C M * L := mul_le_mul_of_nonneg_right (le_max_right _ _) hL0
  have hov := K2.overlap hM (stationary_of_symm hM hS) hL hC hL1 (Uc_nonneg hM0) hW h1
  exact M1.contracts hM (D1.doubly_of_symm hM hS) (mul_pos hA (by linarith)) hM0 hdec h2 hov

/-- Z1 (general kernel): contraction, relaxation and mixing upper bounds with common
constants. -/
theorem upper [Nontrivial α] (hM : IsMarkov H) (hS : ∀ x y, H x y = H y x)
    (hL : ∀ x, 1 / 2 ≤ H x x) {L A M C N : ℝ} (hA : 0 < A) (hL1 : 1 ≤ L) (hM0 : 0 ≤ M)
    (hC : 1 ≤ C) (hdec : M1.Decay H L A M) (hW : K2.WeakVar H C L) (hN : 3 ≤ N)
    (hcard : Real.log (Fintype.card α) ≤ N * Real.log N) :
    M1.Contracts H (M1.δc M) (U1.sBlock (cZ A C M) L) ∧
      tRel H ≤ bZ A C M * L ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        HitExists H ε ∧ (tMix H ε : ℝ) ≤ bZ A C M * L * Real.log (N / ε) := by
  have hcon := contracts hM hS hL hA hL1 hM0 hC hdec hW
  have hc := cZ_nonneg (C := C) (M := M) hA.le
  have hδ := (M1.δc_pos hM0).le
  refine ⟨hcon, ?_, ?_⟩
  · have h1 := U3.tRel_le hM hS hL hδ hcon
    have h2 := U1.sBlock_le hc hL1
    calc tRel H ≤ 4 * (U1.sBlock (cZ A C M) L : ℝ) := h1
      _ ≤ bRel A C M * L := by unfold bRel; nlinarith
      _ ≤ bZ A C M * L :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  · intro ε hε hε2
    obtain ⟨hH, -, hT⟩ := U2.mixing_upper hM hS hA hL1 hc hδ hM0 hN hε hε2 hcard hdec hcon
    refine ⟨hH, hT.trans ?_⟩
    have hv : 0 ≤ Real.log (N / ε) := by
      have := U1.v_ge_one hN hε hε2; linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) hv

end General

/-! ### The family `KF B F` on tables -/

section Tables
variable {D : ℕ}

/-- J2's conclusion as an input: uniform entropy decay for all `F ≥ N²`. -/
def DecayFamily (D : ℕ) : Prop :=
  ∃ A M : ℝ, 0 < A ∧ 0 ≤ M ∧ ∃ N₀ : ℕ, ∀ B : Margins D, N₀ ≤ B.N →
    ∀ F : ℝ, n B ^ 2 ≤ F → M1.Decay (KF B F) (L B F) A M

/-- K2's input as an input: the weak variance bound for all `F ≥ N²`. -/
def WeakVarFamily (D : ℕ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, ∀ B : Margins D, N₀ ≤ B.N →
    ∀ F : ℝ, n B ^ 2 ≤ F → K2.WeakVar (KF B F) C (L B F)

/-- Size threshold for the table-side facts. -/
def NZ (D : ℕ) : ℕ := 4 * D ^ 2 + 4 * D ^ 3 + 3

theorem n_ge_three {B : Margins D} (h : NZ D ≤ B.N) : (3 : ℝ) ≤ n B := by
  unfold n; unfold NZ at h; exact_mod_cast (by omega : 3 ≤ B.N)

theorem F_pos {B : Margins D} (h : NZ D ≤ B.N) {F : ℝ} (hF : n B ^ 2 ≤ F) : 0 < F :=
  lt_of_lt_of_le (by have := n_ge_three h; positivity) hF

theorem one_le_L {B : Margins D} (h : NZ D ≤ B.N) {F : ℝ} (hF : n B ^ 2 ≤ F) :
    1 ≤ L B F := by
  have hn := n_ge_three h
  unfold L
  rw [le_div_iff₀ (by linarith)]
  nlinarith

theorem nontrivial_of {B : Margins D} (hD : 0 < D) (h : NZ D ≤ B.N) : Nontrivial (Ω B) := by
  unfold NZ at h
  have : D ^ 3 ≥ 1 := Nat.one_le_pow _ _ hD
  exact O1.nontrivial hD (by omega) (by omega)

/-- Z1 on tables: common `δ, c, b` and a threshold for all `B` and `F ≥ N²`. -/
theorem upper_family (hD : 0 < D) (hdec : DecayFamily D) (hW : WeakVarFamily D) :
    ∃ δ c b : ℝ, 0 < δ ∧ 0 ≤ c ∧ 0 < b ∧ ∃ N₀ : ℕ, ∀ B : Margins D, N₀ ≤ B.N →
      ∀ F : ℝ, n B ^ 2 ≤ F →
        M1.Contracts (KF B F) δ (U1.sBlock c (L B F)) ∧
        tRel (KF B F) ≤ b * L B F ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
          HitExists (KF B F) ε ∧
          (tMix (KF B F) ε : ℝ) ≤ b * L B F * Real.log (n B / ε) := by
  obtain ⟨A, M, hA, hM0, N₁, hdec⟩ := hdec
  obtain ⟨C, hC, N₂, hW⟩ := hW
  refine ⟨M1.δc M, cZ A C M, bZ A C M, M1.δc_pos hM0, cZ_nonneg hA.le, bZ_pos hA.le,
    max (max N₁ N₂) (NZ D), ?_⟩
  intro B hB F hF
  have hB1 : N₁ ≤ B.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hB
  have hB2 : N₂ ≤ B.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hB
  have hB3 : NZ D ≤ B.N := le_trans (le_max_right _ _) hB
  haveI := nontrivial_of hD hB3
  have hFp := F_pos hB3 hF
  exact upper (B3.KF_markov hFp hF) (B3.KF_symm F) (fun x => B3.KF_lazy x hFp hF)
    hA (one_le_L hB3 hF) hM0 hC (hdec B hB1 F hF) (hW B hB2 F hF) (n_ge_three hB3)
    (U2.log_card_omega_le B)

/-- Z1 for the main kernel `K B = KF B (4R)`: upper bounds of order `n³` and
`n³ log(n/ε)`, with the contraction for the same block. -/
theorem upper_K (hD : 0 < D) (hdec : DecayFamily D) (hW : WeakVarFamily D) :
    ∃ δ c b : ℝ, 0 < δ ∧ 0 ≤ c ∧ 0 < b ∧ ∃ N₀ : ℕ, ∀ B : Margins D, N₀ ≤ B.N →
      M1.Contracts (K B) δ (U1.sBlock c (scale B)) ∧
      tRel (K B) ≤ b * n B ^ 3 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        HitExists (K B) ε ∧
        (tMix (K B) ε : ℝ) ≤ b * n B ^ 3 * Real.log (n B / ε) := by
  obtain ⟨δ, c, b, hδ, hc, hb, N₀, h⟩ := upper_family hD hdec hW
  refine ⟨δ, c, b, hδ, hc, hb, max N₀ (2 * D ^ 2 + NZ D), ?_⟩
  intro B hB
  have hB0 : N₀ ≤ B.N := le_trans (le_max_left _ _) hB
  have hB2 : 2 * D ^ 2 ≤ B.N := by
    have := le_trans (le_max_right _ _) hB; omega
  have hB3 : NZ D ≤ B.N := by
    have := le_trans (le_max_right _ _) hB; omega
  have hF := B2.n_sq_le_four_R hD hB2
  obtain ⟨hcon, hrel, hmix⟩ := h B hB0 (4 * (R B : ℝ)) hF
  have hLs : L B (4 * (R B : ℝ)) = scale B := B2.L_four_R B
  have hsc := B2.scale_le hD hB2
  rw [hLs] at hcon hrel hmix
  refine ⟨hcon, hrel.trans (mul_le_mul_of_nonneg_left hsc hb.le), ?_⟩
  intro ε hε hε2
  obtain ⟨hH, hT⟩ := hmix ε hε hε2
  refine ⟨hH, hT.trans ?_⟩
  have hv : 0 ≤ Real.log (n B / ε) := by
    have := U1.v_ge_one (n_ge_three hB3) hε hε2; linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsc hb.le) hv

end Tables

end DG.Z1
