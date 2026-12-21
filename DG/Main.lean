import DG.Spec
import DG.B4
import DG.Q2
import DG.R1
import DG.Z1
import DG.J3
import DG.K3

noncomputable section
namespace DG.Z2
open DG

/-- The upper branch that Z1 must supply, with one coefficient and one threshold.
This is an explicit integration interface, not an assumption of `DG.main`. -/
structure UpperAt {D : ℕ} (B : Margins D) (b : ℝ) : Prop where
  gap_pos : 0 < 1 - lambdaTwo (K B)
  rel_le : tRel (K B) ≤ b * scale B
  mix_le : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    HitExists (K B) ε ∧
      (tMix (K B) ε : ℝ) ≤ b * scale B * Real.log (n B / ε)

def UpperEstimates (D : ℕ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∃ N₀ : ℕ, ∀ B : Margins D, N₀ ≤ B.N → UpperAt B b

/-- Adapt Z1's common contraction and upper bounds to the final assembly.
The two family estimates remain explicit until their upstream proofs are closed. -/
theorem upperEstimates_of_families {D : ℕ} (hD : 0 < D)
    (hdec : Z1.DecayFamily D) (hvar : Z1.WeakVarFamily D) : UpperEstimates D := by
  obtain ⟨δ, c, b, hδ, _, hb, N₀, hu⟩ := Z1.upper_family hD hdec hvar
  refine ⟨b, hb, max N₀ (max (Z1.NZ D) (2 * D^2)), ?_⟩
  intro B hB
  have h0 : N₀ ≤ B.N := (le_max_left _ _).trans hB
  have hZ : Z1.NZ D ≤ B.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hB
  have h2 : 2 * D^2 ≤ B.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hB
  have hF := B2.four_R_pos hD h2
  have hN := B2.n_sq_le_four_R hD h2
  haveI := Z1.nontrivial_of hD hZ
  obtain ⟨hcon, hrel, hmix⟩ := hu B h0 (4 * (R B : ℝ)) hN
  refine ⟨?_, hrel, hmix⟩
  exact U3.gap_pos (B3.KF_markov hF hN) (B3.KF_symm _)
    (fun x => B3.KF_lazy x hF hN) hδ.le hcon

/-- Small-tolerance existence supplies existence at every positive tolerance. -/
theorem hit_of_upper {D : ℕ} {B : Margins D} {b : ℝ} (hu : UpperAt B b)
    {ε : ℝ} (hε : 0 < ε) : HitExists (K B) ε := by
  have h := (hu.mix_le (min ε (1/2)) (lt_min hε (by norm_num)) (min_le_right _ _)).1
  intro x
  obtain ⟨t, ht⟩ := h x
  exact ⟨t, ht.trans (min_le_left _ _)⟩

/-- The all-start coefficient stays exactly `scale B = 4R/N`. -/
theorem fixedStart_of_upper {D : ℕ} (hD : 0 < D) (hu : UpperEstimates D) :
    FixedStart D := by
  obtain ⟨b, _, Nu, hu⟩ := hu
  intro ε hε hε1
  obtain ⟨C, hC, Nl, hl⟩ := Q2.fixedStart_of_hit D hD ε hε hε1
  refine ⟨C, hC, max Nu Nl, ?_⟩
  intro B hB x
  exact hl B ((le_max_right _ _).trans hB)
    (hit_of_upper (hu B ((le_max_left _ _).trans hB)) hε) x

/-- Combine the log N and log(1/(2ε)) lower bounds without restricting how ε
may depend on N. -/
theorem combine_mixing_lower {n s t ε : ℝ} (hn : 2 ≤ n) (hs : 0 ≤ s)
    (hε : 0 < ε) (hhalf : s * Real.log n ≤ 2 * t)
    (hfine : s * Real.log (1 / (2 * ε)) ≤ 4 * t) :
    s * Real.log (n / ε) / 8 ≤ t := by
  have hn0 : 0 < n := by linarith
  have hlog2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn
  have hid : Real.log (n / ε) = Real.log n + Real.log (1 / (2 * ε)) + Real.log 2 := by
    rw [Real.log_div (ne_of_gt hn0) (ne_of_gt hε),
      Real.log_div one_ne_zero (ne_of_gt (mul_pos (by norm_num) hε)),
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hε), Real.log_one]
    ring
  have hb : Real.log (n / ε) ≤ 2 * Real.log n + Real.log (1 / (2 * ε)) := by
    rw [hid]
    linarith
  have hm := mul_le_mul_of_nonneg_left hb hs
  nlinarith

/-- A single natural threshold ensures `2C ≤ log N`. -/
theorem log_large {C : ℝ} {N : ℕ} (hN : ⌈Real.exp (2 * C)⌉₊ ≤ N)
    (hpos : 0 < (N : ℝ)) : 2 * C ≤ Real.log (N : ℝ) := by
  apply (Real.le_log_iff_exp_le hpos).2
  exact (Nat.le_ceil _).trans (by exact_mod_cast hN)

/-- Z1's upper branch closes both lower branches and supplies common constants.
The upper-branch input is isolated in `UpperEstimates D`. -/
theorem mainBounds_of_upper {D : ℕ} (hD : 0 < D) (hu : UpperEstimates D) :
    MainBounds D := by
  obtain ⟨b, hb, Nu, hu⟩ := hu
  obtain ⟨C, hC, Nl, hl⟩ := Q2.fixedStart_of_hit D hD (1/2) (by norm_num) (by norm_num)
  let a : ℝ := 1 / (32 * (D : ℝ)^4)
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a, max b a, ha, le_max_right _ _,
    max (max Nu Nl) (max (4 * D^2) (max (4 * D^3) ⌈Real.exp (2*C)⌉₊)), ?_⟩
  intro B hB
  have hNu : Nu ≤ B.N := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hB
  have hNl : Nl ≤ B.N := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hB
  have h4 : 4 * D^2 ≤ B.N := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hB
  have h3 : 4 * D^3 ≤ B.N :=
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hB
  have hCeil : ⌈Real.exp (2*C)⌉₊ ≤ B.N :=
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hB
  have h2 : 2 * D^2 ≤ B.N := by omega
  have hn := B2.n_pos hD h2
  have hn2 := B2.two_le_n hD h2
  have hs := B2.scale_pos hD h2
  have hF := B2.four_R_pos hD h2
  have hNsq := B2.n_sq_le_four_R hD h2
  have hupper := hu B hNu
  have hscale : a * n B ^ 3 ≤ scale B / 8 := by
    calc
      a * n B ^ 3 = (n B ^ 3 / (4 * (D : ℝ)^4)) / 8 := by dsimp [a]; ring
      _ ≤ scale B / 8 := div_le_div_of_nonneg_right (B2.scale_ge hD h2) (by norm_num)
  have hrel : scale B / 2 ≤ tRel (K B) :=
    R1.tRel_ge hD h4 h3 hF hNsq hupper.gap_pos
  have hrelUpper : tRel (K B) ≤ max b a * n B^3 := calc
    _ ≤ b * scale B := hupper.rel_le
    _ ≤ b * n B^3 := mul_le_mul_of_nonneg_left (B2.scale_le hD h2) hb.le
    _ ≤ max b a * n B^3 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  refine ⟨⟨by linarith, hrelUpper⟩, ?_⟩
  intro ε hε hε2
  have hhit := (hupper.mix_le ε hε hε2).1
  have hlog0 : 0 ≤ Real.log (n B / ε) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ hε).2
    linarith
  have hlogC : 2 * C ≤ Real.log (n B) := log_large hCeil hn
  let x : Ω B := X (canonicalMatching B)
  have hhalf := hl B hNl (hit_of_upper hupper (by norm_num : (0 : ℝ) < 1/2)) x
  have hmono : tHit (K B) x (1/2) ≤ tHit (K B) x ε :=
    D2.tHit_le_of_dist_le ((D2.dist_tHit_le (hhit x)).trans hε2)
  have htm : (tHit (K B) x (1/2) : ℝ) ≤ (tMix (K B) ε : ℝ) := by
    exact_mod_cast hmono.trans (D2.tHit_le_tMix (K B) ε x)
  have hhalf' : scale B * Real.log (n B) ≤ 2 * (tMix (K B) ε : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlogC hs.le
    nlinarith only [hhalf, htm, this]
  have hn4 : 4 ≤ n B := by
    unfold n
    exact_mod_cast R1.four_le_N hD h4
  have hq : q B (4 * (R B : ℝ)) ≤ 1/4 := by
    unfold q
    rw [div_le_iff₀ hF]
    nlinarith only [hNsq, mul_nonneg hn.le (sub_nonneg.mpr hn4)]
  have hfine := R1.tMix_ge hD h4 h3 hF hNsq hq hhit
  change scale B * Real.log (1 / (2 * ε)) / 4 ≤ (tMix (K B) ε : ℝ) at hfine
  have hlower : scale B * Real.log (n B / ε) / 8 ≤ (tMix (K B) ε : ℝ) :=
    combine_mixing_lower hn2 hs.le hε hhalf' (by linarith [hfine])
  constructor
  · have := mul_le_mul_of_nonneg_right hscale hlog0
    linarith only [this, hlower]
  · calc
      _ ≤ b * scale B * Real.log (n B / ε) := (hupper.mix_le ε hε hε2).2
      _ ≤ b * n B^3 * Real.log (n B / ε) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (B2.scale_le hD h2) hb.le) hlog0
      _ ≤ max b a * n B^3 * Real.log (n B / ε) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hlog0

/-- Assemble the upper branch and the independently proved lower branches. -/
theorem main_of_upper (hu : ∀ D : ℕ, 0 < D → UpperEstimates D) : MainStatement := by
  intro D hD
  exact ⟨mainBounds_of_upper hD (hu D hD), fixedStart_of_upper hD (hu D hD)⟩

/-- Quantified assembly interface for the entropy and weak variance branches. -/
theorem main_of_families
    (hdec : ∀ D : ℕ, 0 < D → Z1.DecayFamily D)
    (hvar : ∀ D : ℕ, 0 < D → Z1.WeakVarFamily D) : MainStatement :=
  main_of_upper (fun D hD => upperEstimates_of_families hD (hdec D hD) (hvar D hD))

end DG.Z2

namespace DG

/-- The main mixing and relaxation theorem, with no additional hypotheses. -/
theorem main : MainStatement :=
  Z2.main_of_families J3.decayFamily K3.weakVarFamily

end DG
