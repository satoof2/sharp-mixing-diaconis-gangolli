import DG.D1
import DG.F1
import DG.F2
import DG.F3
import DG.G1
import DG.G2
import DG.M1
import DG.SlotContract
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen

noncomputable section
set_option linter.unusedSectionVars false
open scoped BigOperators
namespace DG.J2
open DG DG.D1

/-! ## General finite kernels -/

section General
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem π_pos [Nonempty α] (x : α) : 0 < (π x : ℝ) := by
  simp only [π]; exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos)

theorem prob_π [Nonempty α] : Prob (π : α → ℝ) := M1.prob_π

theorem act_eq_sum (H : Kernel α) (f : α → ℝ) (x : α) :
    act H f x = ∑ y, H x y * f y := rfl

/-- Jensen for a Markov kernel: `φ(Hf) ≤ H φ(f)` with `φ(t) = t log t`. -/
theorem mul_log_act_le {H : Kernel α} (hM : IsMarkov H) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x)
    (x : α) :
    act H f x * Real.log (act H f x) ≤ act H (fun y => f y * Real.log (f y)) x := by
  have h := Real.convexOn_mul_log.map_sum_le (t := Finset.univ) (w := H x) (p := f)
    (fun y _ => (hM x).1 y) (hM x).2 (fun y _ => Set.mem_Ici.mpr (hf y))
  simpa only [smul_eq_mul, act_eq_sum] using h

/-- Entropy is nonincreasing under a doubly stochastic Markov kernel. -/
theorem Ent_act_le {H : Kernel α} (hM : IsMarkov H) (hD : IsDoublyStochastic H)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : Ent π (act H f) ≤ Ent π f := by
  unfold Ent
  rw [show E π (act H f) = E π f from E_π_act hD f]
  have h1 : E π (fun x => act H f x * Real.log (act H f x)) ≤
      E π (act H (fun y => f y * Real.log (f y))) :=
    F3.E_mono (fun x => by simp only [π]; positivity) fun x => mul_log_act_le hM hf x
  rw [E_π_act hD] at h1
  linarith

/-- Averaged local entropy equals the entropy drop. -/
theorem E_local_Ent {H : Kernel α} (hD : IsDoublyStochastic H) (f : α → ℝ) :
    E π (fun x => Ent (H x) f) = Ent π f - Ent π (act H f) := by
  have e : (fun x => Ent (H x) f) = fun x =>
      act H (fun y => f y * Real.log (f y)) x - act H f x * Real.log (act H f x) := by
    funext x; rfl
  rw [e, M1.E_sub, E_π_act hD]
  unfold Ent
  rw [show E π (act H f) = E π f from E_π_act hD f]
  ring

/-- Convexity for the lazy mixture `H = (1-p) I + p Q`. -/
theorem Ent_mix_act_le {H G : Kernel α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hmix : ∀ x y, H x y = (1 - p) * (if x = y then 1 else 0) + p * G x y)
    (hG : IsMarkov G) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    Ent π (act H f) ≤ (1 - p) * Ent π f + p * Ent π (act G f) := by
  have e : act H f = fun x => (1 - p) * f x + p * act G f x := by
    funext x
    simp only [act_eq_sum, hmix, add_mul, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
  rw [e]
  exact F2.Ent_two_le (fun x => by simp only [π]; positivity) (by linarith) hp0 hf
    (fun x => M1.act_nonneg hG hf x)

/-- The entropy drop of the lazy mixture dominates `p` times that of `G`. -/
theorem drop_mix_ge {H G : Kernel α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hmix : ∀ x y, H x y = (1 - p) * (if x = y then 1 else 0) + p * G x y)
    (hG : IsMarkov G) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    p * (Ent π f - Ent π (act G f)) ≤ Ent π f - Ent π (act H f) := by
  have := Ent_mix_act_le hp0 hp1 hmix hG hf
  linarith

/-! ### Absorbing the error and iterating -/

/-- One-step estimate with constant `C`, time scale `L` and potential `T`. -/
def OneStep (H : Kernel α) (C L : ℝ) (T : α → ℝ) : Prop :=
  ∀ f : α → ℝ, Density π f →
    Ent π f ≤ C * L * (Ent π f - Ent π (act H f)) + C * (1 + E π (fun x => f x * T x))

/-- `A = max 1 (2C)`. -/
def Ac (C : ℝ) : ℝ := max 1 (2 * C)
/-- `M = 2C + log G`. -/
def Mc (C G : ℝ) : ℝ := 2 * C + Real.log G

theorem one_le_Ac (C : ℝ) : 1 ≤ Ac C := le_max_left _ _

theorem Mc_nonneg {C G : ℝ} (hC : 0 ≤ C) (hG : 1 ≤ G) : 0 ≤ Mc C G := by
  unfold Mc; have := Real.log_nonneg hG; linarith

theorem act_density [Nonempty α] {H : Kernel α} (hM : IsMarkov H)
    (hD : IsDoublyStochastic H) {f : α → ℝ} (hf : Density π f) :
    Density π (act H f) :=
  ⟨fun x => M1.act_nonneg hM hf.1 x, by rw [E_π_act hD, hf.2]⟩

/-- Absorption: `Ent f ≤ A L Δ + M`. -/
theorem absorb [Nonempty α] {H : Kernel α} (hM : IsMarkov H) (hD : IsDoublyStochastic H)
    {C L G : ℝ} {T : α → ℝ} (_hC : 0 ≤ C) (hL : 0 < L)
    (hG : E π (fun x => Real.exp (2 * C * T x)) ≤ G)
    (hstep : OneStep H C L T) {f : α → ℝ} (hf : Density π f) :
    Ent π f ≤ Ac C * L * (Ent π f - Ent π (act H f)) + Mc C G := by
  have hΔ : 0 ≤ Ent π f - Ent π (act H f) := sub_nonneg.mpr (Ent_act_le hM hD hf.1)
  have hvar := F3.E_mul_le_Ent_add_log_density prob_π hf (fun x => 2 * C * T x)
  have hEpos : 0 < E π (fun x => Real.exp (2 * C * T x)) := by
    unfold E
    exact Finset.sum_pos (fun x _ => mul_pos (π_pos x) (Real.exp_pos _)) Finset.univ_nonempty
  have hlog := Real.log_le_log hEpos hG
  have e : E π (fun x => f x * (2 * C * T x)) = 2 * C * E π (fun x => f x * T x) := by
    rw [← M1.E_const_mul]; congr 1; funext x; ring
  rw [e] at hvar
  have h1 := hstep f hf
  have h2 : 2 * C * (L * (Ent π f - Ent π (act H f))) ≤
      Ac C * (L * (Ent π f - Ent π (act H f))) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hL.le hΔ)
  unfold Mc
  nlinarith

/-- One-step contraction of the entropy of a density. -/
theorem step_le [Nonempty α] {H : Kernel α} (hM : IsMarkov H) (hD : IsDoublyStochastic H)
    {C L G : ℝ} {T : α → ℝ} (hC : 0 ≤ C) (hL : 0 < L)
    (hG : E π (fun x => Real.exp (2 * C * T x)) ≤ G)
    (hstep : OneStep H C L T) {f : α → ℝ} (hf : Density π f) :
    Ent π (act H f) ≤ (1 - 1 / (Ac C * L)) * Ent π f + 1 / (Ac C * L) * Mc C G := by
  have ha : 0 < Ac C * L := mul_pos (by linarith [one_le_Ac C]) hL
  have h := absorb hM hD hC hL hG hstep hf
  have h' : (Ent π f - Mc C G) / (Ac C * L) ≤ Ent π f - Ent π (act H f) := by
    rw [div_le_iff₀ ha]; linarith
  have e : (1 - 1 / (Ac C * L)) * Ent π f + 1 / (Ac C * L) * Mc C G =
      Ent π f - (Ent π f - Mc C G) / (Ac C * L) := by
    field_simp
    ring
  rw [e]; linarith

/-- Iterated decay for densities. -/
theorem decay_density [Nonempty α] {H : Kernel α} (hM : IsMarkov H)
    (hD : IsDoublyStochastic H) {C L G : ℝ} {T : α → ℝ} (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hG1 : 1 ≤ G) (hG : E π (fun x => Real.exp (2 * C * T x)) ≤ G)
    (hstep : OneStep H C L T) {f : α → ℝ} (hf : Density π f) (t : ℕ) :
    Ent π (act (powK H t) f) ≤ Real.exp (-(t : ℝ) / (Ac C * L)) * Ent π f + Mc C G := by
  set a := Ac C * L with ha_def
  have ha1 : 1 ≤ a := by
    have := one_le_Ac C; nlinarith
  set η := 1 / a with hη
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 := by rw [hη, div_le_one (by linarith)]; exact ha1
  set M := Mc C G
  have hM0 : 0 ≤ M := Mc_nonneg hC hG1
  have hdens : ∀ t, Density π (act (powK H t) f) := fun t =>
    ⟨fun x => M1.act_nonneg (isMarkov_powK hM t) hf.1 x, by
      rw [E_π_act_powK hD, hf.2]⟩
  have hrec : ∀ t, Ent π (act (powK H t) f) - M ≤ (1 - η) ^ t * (Ent π f - M) := by
    intro t
    induction t with
    | zero => rw [act_powK_zero]; simp
    | succ t ih =>
      rw [act_powK_succ']
      have h1 := step_le hM hD hC (by linarith) hG hstep (hdens t)
      have h2 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ 1 - η)
      rw [pow_succ]
      nlinarith
  have hE0 : 0 ≤ Ent π f := F1.Ent_nonneg prob_π hf.1
  have hpow : (1 - η) ^ t ≤ Real.exp (-(t : ℝ) / a) := by
    have h1 : 1 - η ≤ Real.exp (-η) := by
      have := Real.add_one_le_exp (-η); linarith
    calc (1 - η) ^ t ≤ Real.exp (-η) ^ t := pow_le_pow_left₀ (by linarith) h1 t
      _ = Real.exp (-(t : ℝ) / a) := by
        rw [← Real.exp_nat_mul]; congr 1; rw [hη]; ring
  have h := hrec t
  have h3 : (1 - η) ^ t * (Ent π f - M) ≤ (1 - η) ^ t * Ent π f :=
    mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) t)
  have h4 := mul_le_mul_of_nonneg_right hpow hE0
  linarith

/-- Decay at all masses: the `M1.Decay` predicate. -/
theorem decay [Nonempty α] {H : Kernel α} (hM : IsMarkov H) (hD : IsDoublyStochastic H)
    {C L G : ℝ} {T : α → ℝ} (hC : 0 ≤ C) (hL : 1 ≤ L) (hG1 : 1 ≤ G)
    (hG : E π (fun x => Real.exp (2 * C * T x)) ≤ G) (hstep : OneStep H C L T) :
    M1.Decay H L (Ac C) (Mc C G) := by
  intro f hf t
  have hπ : Prob (π : α → ℝ) := prob_π
  set P := powK H t
  have hPM : IsMarkov P := isMarkov_powK hM t
  have hPD : IsDoublyStochastic P := doubly_powK hD t
  set m := E π f with hm
  rcases (F3.E_nonneg hπ.1 hf).eq_or_lt with h0 | hpos
  · have hE' : E π (act P f) = 0 := by rw [E_π_act hPD]; exact h0.symm
    rw [F2.Ent_eq_zero_of_E_eq_zero hπ.1 hf h0.symm,
      F2.Ent_eq_zero_of_E_eq_zero hπ.1 (M1.act_nonneg hPM hf) hE']
    rw [hm, ← h0]; simp
  obtain ⟨g, hg⟩ : ∃ g : α → ℝ, g = fun x => m⁻¹ * f x := ⟨_, rfl⟩
  have hgd : Density π g := by
    refine ⟨fun x => by rw [hg]; exact mul_nonneg (inv_nonneg.mpr hpos.le) (hf x), ?_⟩
    rw [hg, M1.E_const_mul, ← hm, inv_mul_cancel₀ hpos.ne']
  have hfg : f = fun x => m * g x := by
    funext x; rw [hg]; field_simp
  have hact : act P f = fun x => m * act P g x := by
    funext x; rw [hfg]; exact M1.act_const_mul P g m x
  have hd := decay_density hM hD hC hL hG1 hG hstep hgd t
  rw [hact, F1.Ent_const_mul]
  conv_rhs => rw [hfg, F1.Ent_const_mul]
  have := mul_le_mul_of_nonneg_left hd hpos.le
  nlinarith

end General

/-! ## The tail moment on `Ω B` -/

section Omega
variable {D : ℕ} {B : Margins D}

theorem E_pow_T (B : Margins D) (z : ℝ) :
    E π (fun x : Ω B => z ^ T x) =
      ∑ j ∈ Finset.range (B.N + 1), G1.levelMass B j * z ^ j := by
  simp_rw [G1.levelMass_eq, Finset.sum_mul]
  unfold E
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (B.N + 1))
    (g := fun x : Ω B => T x)
    (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (G1.T_le_N x)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr ?_ fun x hx => ?_
  · ext x; simp [G1.level]
  · have : T x = j := by simpa [G1.level] using hx
    simp only [this]

/-- Tail bound `E_π z^T ≤ 2 z^b`. -/
theorem tail_le (hD : 0 < D) (hN : 4 * D ^ 3 ≤ B.N) {z : ℝ} (hz : 1 ≤ z) :
    E π (fun x : Ω B => z ^ T x) ≤
      2 * z ^ (⌊2 * (8 * (D : ℝ) ^ 4) * (z + z ^ 2)⌋₊ + 1) := by
  haveI := omega_nonempty B
  rw [E_pow_T]
  refine G2.moment_le_floor (G1.levelMass B) (8 * (D : ℝ) ^ 4) z (B.N + 1)
    G1.levelMass_nonneg (by positivity) hz (G1.levelMass_rec_one hD hN) ?_ ?_
    G1.levelMass_sum
  · intro j
    have := G1.levelMass_rec_add_two (B := B) j hD hN
    push_cast at this; exact this
  · intro j hj; exact G1.levelMass_eq_zero (by omega)

/-- The constant `G(D, C) = 2 z^b` with `z = exp(2C)`. -/
def Gc (D : ℕ) (C : ℝ) : ℝ :=
  2 * Real.exp (2 * C) ^ (⌊2 * (8 * (D : ℝ) ^ 4) *
    (Real.exp (2 * C) + Real.exp (2 * C) ^ 2)⌋₊ + 1)

theorem one_le_Gc (D : ℕ) {C : ℝ} (hC : 0 ≤ C) : 1 ≤ Gc D C := by
  unfold Gc
  have : 1 ≤ Real.exp (2 * C) := Real.one_le_exp (by linarith)
  have := one_le_pow₀ (n := ⌊2 * (8 * (D : ℝ) ^ 4) *
    (Real.exp (2 * C) + Real.exp (2 * C) ^ 2)⌋₊ + 1) this
  linarith

theorem exp_tail_le (hD : 0 < D) (hN : 4 * D ^ 3 ≤ B.N) {C : ℝ} (hC : 0 ≤ C) :
    E π (fun x : Ω B => Real.exp (2 * C * (T x : ℝ))) ≤ Gc D C := by
  have e : (fun x : Ω B => Real.exp (2 * C * (T x : ℝ))) =
      fun x => Real.exp (2 * C) ^ T x := by
    funext x; rw [← Real.exp_nat_mul]; ring_nf
  rw [e]
  exact tail_le hD hN (Real.one_le_exp (by linarith))

/-! ## The one-step estimate on `Ω B` -/

/-- The local estimate supplied by H4, J1 and I2:
`Ent_π f ≤ C N E_π Ent_{Q(x,·)} f + C (1 + E_π (f T))` for densities. -/
def LocalEst (B : Margins D) (C : ℝ) : Prop :=
  ∀ f : Ω B → ℝ, Density π f →
    Ent π f ≤ C * n B * E π (fun x => Ent (Q B x) f) +
      C * (1 + E π (fun x => f x * (T x : ℝ)))

theorem n_pos_of (hD : 0 < D) (hN : 4 * D ^ 3 ≤ B.N) : 0 < n B := by
  unfold n
  have : 0 < B.N := lt_of_lt_of_le (by positivity) hN
  exact_mod_cast this

theorem one_le_n_of (hD : 0 < D) (hN : 4 * D ^ 3 ≤ B.N) : 1 ≤ n B := by
  unfold n
  have h3 : 1 ≤ D ^ 3 := Nat.one_le_pow _ _ hD
  have : 1 ≤ B.N := by omega
  exact Nat.one_le_cast.mpr this

theorem Q_markov (hn : 0 < n B) : IsMarkov (Q B) :=
  B3.KF_markov (by positivity) le_rfl

theorem KF_doubly {F : ℝ} (hF : 0 < F) (hN : n B ^ 2 ≤ F) :
    IsDoublyStochastic (KF B F) :=
  doubly_of_symm (B3.KF_markov hF hN) (fun x y => B3.KF_symm F x y)

/-- The local estimate gives the one-step estimate for `KF B F`, `F ≥ N²`. -/
theorem oneStep_KF {C : ℝ} (hC : 0 ≤ C) (hn : 0 < n B) (hloc : LocalEst B C) {F : ℝ}
    (hF : n B ^ 2 ≤ F) :
    OneStep (KF B F) C (L B F) (fun x => (T x : ℝ)) := by
  intro f hf
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hF
  have hQ := Q_markov hn
  have hQD : IsDoublyStochastic (Q B) := doubly_of_symm hQ (fun x y => B3.KF_symm _ x y)
  have hp0 : 0 ≤ p B F := by unfold p; positivity
  have hp1 : p B F ≤ 1 := by unfold p; rw [div_le_one hF0]; exact hF
  have hNne : B.N ≠ 0 := by
    intro h; unfold n at hn; rw [h] at hn; simp at hn
  have hmix := B3.kernel_mix (B := B) hF0.ne' hNne
  have hdrop := drop_mix_ge hp0 hp1 hmix hQ hf.1
  have h1 := hloc f hf
  rw [E_local_Ent hQD] at h1
  have hLp : L B F * p B F = n B := by
    unfold L p; field_simp; ring
  have hCL : 0 ≤ C * L B F := mul_nonneg hC (by unfold L; positivity)
  have h2 := mul_le_mul_of_nonneg_left hdrop hCL
  have e : C * L B F * (p B F * (Ent π f - Ent π (act (Q B) f))) =
      C * n B * (Ent π f - Ent π (act (Q B) f)) := by
    rw [← hLp]; ring
  rw [e] at h2
  linarith

theorem one_le_L {F : ℝ} (hD : 0 < D) (hN : 4 * D ^ 3 ≤ B.N) (hF : n B ^ 2 ≤ F) :
    1 ≤ L B F := by
  have hn := n_pos_of hD hN
  have hn1 := one_le_n_of hD hN
  unfold L
  rw [le_div_iff₀ hn]
  nlinarith

/-- J2: entropy decay for `KF B F` with `F ≥ N²`, given the local estimate. -/
theorem decay_KF (hD : 0 < D) (hN : 4 * D ^ 3 ≤ B.N) {C : ℝ} (hC : 0 ≤ C)
    (hloc : LocalEst B C) {F : ℝ} (hF : n B ^ 2 ≤ F) :
    M1.Decay (KF B F) (L B F) (Ac C) (Mc C (Gc D C)) := by
  haveI := omega_nonempty B
  have hn := n_pos_of hD hN
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hF
  exact decay (B3.KF_markov hF0 hF) (KF_doubly hF0 hF) hC (one_le_L hD hN hF)
    (one_le_Gc D hC) (exp_tail_le hD hN hC) (oneStep_KF hC hn hloc hF)

theorem Mc_pos (D : ℕ) {C : ℝ} (hC : 0 ≤ C) : 0 < Mc C (Gc D C) := by
  unfold Mc Gc
  have hz : 1 ≤ Real.exp (2 * C) := Real.one_le_exp (by linarith)
  have hpow := one_le_pow₀ (n := ⌊2 * (8 * (D : ℝ) ^ 4) *
    (Real.exp (2 * C) + Real.exp (2 * C) ^ 2)⌋₊ + 1) hz
  have : Real.log 2 ≤ Real.log (2 * Real.exp (2 * C) ^ (⌊2 * (8 * (D : ℝ) ^ 4) *
      (Real.exp (2 * C) + Real.exp (2 * C) ^ 2)⌋₊ + 1)) :=
    Real.log_le_log (by norm_num) (by linarith)
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  linarith

/-- Quantified form: constants depend only on `D` (through `C`). -/
theorem decay_exists (D : ℕ) (hD : 0 < D) {C : ℝ} (hC : 0 ≤ C) (N₀ : ℕ)
    (hloc : ∀ B : Margins D, N₀ ≤ B.N → LocalEst B C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ M : ℝ, 0 < M ∧ ∃ N₁ : ℕ, ∀ B : Margins D, N₁ ≤ B.N →
      ∀ F : ℝ, n B ^ 2 ≤ F → M1.Decay (KF B F) (L B F) A M :=
  ⟨Ac C, one_le_Ac C, Mc C (Gc D C), Mc_pos D hC, max N₀ (4 * D ^ 3), fun B hB _ hF =>
    decay_KF hD (le_trans (le_max_right _ _) hB) hC (hloc B (le_trans (le_max_left _ _) hB)) hF⟩

end Omega

end DG.J2
