import DG.D2
import DG.M1
import DG.U1
import DG.SlotSurjection

noncomputable section
set_option linter.unusedSectionVars false
open scoped BigOperators
namespace DG.U2
open DG DG.D1 DG.D2

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Entropy of the point density -/

theorem E_one [Nonempty α] : E π (fun _ : α => (1 : ℝ)) = 1 := by
  simp only [E, mul_one]; exact sum_π

theorem Ent_one [Nonempty α] : Ent π (fun _ : α => (1 : ℝ)) = 0 := by
  rw [Ent, E_one, Real.log_one, mul_zero, sub_zero]
  simp [E]

theorem Ent_dens_zero [Nonempty α] (H : Kernel α) (x : α) :
    Ent π (dens H x 0) = Real.log (Fintype.card α) := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hE : E π (dens H x 0) = 1 := by
    simp only [E, dens_zero, π, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    exact inv_mul_cancel₀ hc
  have hEl : E π (fun y => dens H x 0 y * Real.log (dens H x 0 y)) =
      Real.log (Fintype.card α) := by
    have : ∀ y, π y * (dens H x 0 y * Real.log (dens H x 0 y)) =
        if x = y then Real.log (Fintype.card α) else 0 := by
      intro y
      rw [dens_zero]
      split_ifs
      · simp only [π]; field_simp
      · simp
    simp only [E, this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Ent, hEl, hE, Real.log_one, mul_zero, sub_zero]

/-! ### The block iteration -/

/-- One block: the positive and negative parts of `H^s (f - g)`. -/
def step (H : Kernel α) (s : ℕ) (p : (α → ℝ) × (α → ℝ)) : (α → ℝ) × (α → ℝ) :=
  (fun x => max (act (powK H s) (fun y => p.1 y - p.2 y) x) 0,
   fun x => max (-act (powK H s) (fun y => p.1 y - p.2 y) x) 0)

/-- The pair after `j` blocks. -/
def pairSeq (H : Kernel α) (s : ℕ) (p : (α → ℝ) × (α → ℝ)) : ℕ → (α → ℝ) × (α → ℝ)
  | 0 => p
  | j + 1 => step H s (pairSeq H s p j)

theorem step_sub (H : Kernel α) (s : ℕ) (p : (α → ℝ) × (α → ℝ)) (x : α) :
    (step H s p).1 x - (step H s p).2 x = act (powK H s) (fun y => p.1 y - p.2 y) x := by
  simp only [step]
  rcases le_total 0 (act (powK H s) (fun y => p.1 y - p.2 y) x) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

theorem act_dens_sub_one {H : Kernel α} (hM : IsMarkov H) (hS : IsSymm H) (x : α)
    (t s : ℕ) :
    act (powK H s) (fun y => dens H x t y - 1) = fun y => dens H x (t + s) y - 1 := by
  funext z
  have h1 := M1.act_sub (powK H s) (dens H x t) (fun _ => (1 : ℝ)) z
  rw [h1, act_const _ (isMarkov_powK hM s)]
  rw [dens_eq_act hS x t, ← act_powK_add, dens_eq_act hS x (t + s), Nat.add_comm s t]

/-- Invariants of the iteration started from `(dens H x t₀, 1)`. -/
theorem pairSeq_spec [Nonempty α] {H : Kernel α} (hM : IsMarkov H) (hS : IsSymm H)
    {δ : ℝ} {s : ℕ} (hcon : M1.Contracts H δ s) (x : α) (t₀ : ℕ) :
    ∀ j, (∀ y, (pairSeq H s (dens H x t₀, fun _ => 1) j).1 y
            - (pairSeq H s (dens H x t₀, fun _ => 1) j).2 y = dens H x (t₀ + s * j) y - 1) ∧
      EqualMass π (pairSeq H s (dens H x t₀, fun _ => 1) j).1
        (pairSeq H s (dens H x t₀, fun _ => 1) j).2 ∧
      Φ δ (pairSeq H s (dens H x t₀, fun _ => 1) j).1
          (pairSeq H s (dens H x t₀, fun _ => 1) j).2
        ≤ (3 / 4 : ℝ) ^ j * Φ δ (dens H x t₀) (fun _ => 1)
  | 0 => by
    refine ⟨fun y => by simp [pairSeq], ?_, by simp [pairSeq]⟩
    refine ⟨(density_dens hM x t₀).1, fun _ => zero_le_one, ?_⟩
    simp only [pairSeq]; rw [(density_dens hM x t₀).2, E_one]
  | j + 1 => by
    obtain ⟨hd, hEM, hΦ⟩ := pairSeq_spec hM hS hcon x t₀ j
    set p := pairSeq H s (dens H x t₀, fun _ => 1) j
    have hsucc : pairSeq H s (dens H x t₀, fun _ => 1) (j + 1) = step H s p := rfl
    have hfun : (fun y => p.1 y - p.2 y) = fun y => dens H x (t₀ + s * j) y - 1 :=
      funext hd
    have hd' : ∀ y, (step H s p).1 y - (step H s p).2 y =
        dens H x (t₀ + s * (j + 1)) y - 1 := by
      intro y
      rw [step_sub, hfun, act_dens_sub_one hM hS]
      ring_nf
    rw [hsucc]
    refine ⟨hd', ⟨fun _ => le_max_right _ _, fun _ => le_max_right _ _, ?_⟩, ?_⟩
    · have h0 : E π (fun y => (step H s p).1 y - (step H s p).2 y) = 0 := by
        simp only [hd', M1.E_sub, (density_dens hM x _).2, E_one, sub_self]
      rw [M1.E_sub] at h0; linarith
    · have hc := hcon p.1 p.2 hEM
      calc Φ δ (step H s p).1 (step H s p).2 ≤ 3 / 4 * Φ δ p.1 p.2 := hc
        _ ≤ 3 / 4 * ((3 / 4 : ℝ) ^ j * Φ δ (dens H x t₀) (fun _ => 1)) :=
          mul_le_mul_of_nonneg_left hΦ (by norm_num)
        _ = (3 / 4 : ℝ) ^ (j + 1) * Φ δ (dens H x t₀) (fun _ => 1) := by ring

/-- TV is bounded by the potential of any nonnegative pair whose difference is
the current density minus one. -/
theorem dist_le_Φ [Nonempty α] {H : Kernel α} (hM : IsMarkov H) {δ : ℝ} (hδ : 0 ≤ δ)
    (x : α) (t : ℕ) {f g : α → ℝ} (hf : ∀ y, 0 ≤ f y) (hg : ∀ y, 0 ≤ g y)
    (hd : ∀ y, f y - g y = dens H x t y - 1) : dist H x t ≤ Φ δ f g := by
  rw [dist_eq_dens_pos hM]
  have h1 : E π (fun y => max (dens H x t y - 1) 0) ≤ E π f :=
    F3.E_mono (prob_π).1 fun y => by rw [← hd]; exact max_le (by linarith [hg y]) (hf y)
  have h2 : 0 ≤ Ent π f + Ent π g := add_nonneg (F1.Ent_nonneg prob_π hf)
    (F1.Ent_nonneg prob_π hg)
  unfold Φ; nlinarith

/-- Distance after `t₀ + s j` steps from any start. -/
theorem dist_block_le [Nonempty α] {H : Kernel α} (hM : IsMarkov H) (hS : IsSymm H)
    {δ : ℝ} (hδ : 0 ≤ δ) {s : ℕ} (hcon : M1.Contracts H δ s) (x : α) (t₀ j : ℕ) :
    dist H x (t₀ + s * j) ≤ (3 / 4 : ℝ) ^ j * Φ δ (dens H x t₀) (fun _ => 1) := by
  obtain ⟨hd, ⟨hf, hg, _⟩, hΦ⟩ := pairSeq_spec hM hS hcon x t₀ j
  exact (dist_le_Φ hM hδ x _ hf hg hd).trans hΦ

/-- Initial potential after the entropy decay phase. -/
theorem Φ_init_le [Nonempty α] {H : Kernel α} (hM : IsMarkov H) (hS : IsSymm H)
    {L A M δ : ℝ} (hδ : 0 ≤ δ) (hdec : M1.Decay H L A M) (x : α) {t₀ : ℕ}
    (hent : Real.exp (-(t₀ : ℝ) / (A * L)) * Real.log (Fintype.card α) + M ≤ M + 1) :
    Φ δ (dens H x t₀) (fun _ => 1) ≤ 1 + δ * (M + 1) := by
  have hden := density_dens hM x t₀
  have h := hdec (dens H x 0) (density_dens hM x 0).1 t₀
  rw [← dens_eq_act hS, Ent_dens_zero, (density_dens hM x 0).2, mul_one] at h
  unfold Φ
  rw [hden.2, Ent_one, add_zero]
  have := mul_le_mul_of_nonneg_left (h.trans hent) hδ
  linarith

/-! ### Hitting time and mixing upper bound -/

/-- General form: once the block bound is below `ε` at a common time `T`,
`HitExists` holds and `tMix ≤ T`. -/
theorem hit_and_tMix_le [Nonempty α] {H : Kernel α} (hM : IsMarkov H) (hS : IsSymm H)
    {ε : ℝ} {T : ℕ} (hT : ∀ x, dist H x T ≤ ε) :
    HitExists H ε ∧ tMix H ε ≤ T :=
  ⟨fun x => ⟨T, hT x⟩, (tMix_le_iff_of_symm hM hS (fun x => ⟨T, hT x⟩) T).2 hT⟩

/-- Uniform hitting time from point densities, with `t₀`, `j` as in U1. -/
theorem dist_uniform_le [Nonempty α] {H : Kernel α} (hM : IsMarkov H) (hS : IsSymm H)
    {L A M δ N ε : ℝ} (hAL : 0 < A * L) (hδ : 0 ≤ δ) (hM0 : 0 ≤ M) (hN : 3 ≤ N)
    (hε : 0 < ε) (hcard : Real.log (Fintype.card α) ≤ N * Real.log N)
    (hdec : M1.Decay H L A M) {s : ℕ} (hcon : M1.Contracts H δ s) (x : α) :
    dist H x (U1.t0 A L N + s * U1.jBlocks δ M ε) ≤ ε := by
  have hent : Real.exp (-((U1.t0 A L N : ℕ) : ℝ) / (A * L)) * Real.log (Fintype.card α) + M
      ≤ M + 1 := by
    rw [neg_div]; exact U1.t0_decay_le hAL hN hcard le_rfl
  have hΦ := Φ_init_le hM hS hδ hdec x hent
  have hb := dist_block_le hM hS hδ hcon x (U1.t0 A L N) (U1.jBlocks δ M ε)
  have hj := U1.jBlocks_suff hδ hM0 hε (M := M)
  have := mul_le_mul_of_nonneg_left hΦ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (U1.jBlocks δ M ε))
  linarith

/-- U2: `HitExists` and the mixing upper bound for a general symmetric kernel. -/
theorem mixing_upper [Nonempty α] {H : Kernel α} (hM : IsMarkov H) (hS : IsSymm H)
    {L A M δ c N ε : ℝ} (hA : 0 < A) (hL : 1 ≤ L) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hM0 : 0 ≤ M) (hN : 3 ≤ N) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hcard : Real.log (Fintype.card α) ≤ N * Real.log N)
    (hdec : M1.Decay H L A M) (hcon : M1.Contracts H δ (U1.sBlock c L)) :
    HitExists H ε ∧
      tMix H ε ≤ U1.t0 A L N + U1.sBlock c L * U1.jBlocks δ M ε ∧
      (tMix H ε : ℝ) ≤ U1.coef A c δ M * L * Real.log (N / ε) := by
  have hAL : 0 < A * L := mul_pos hA (by linarith)
  obtain ⟨hH, hT⟩ := hit_and_tMix_le hM hS
    (dist_uniform_le hM hS hAL hδ hM0 hN hε hcard hdec hcon)
  refine ⟨hH, hT, ?_⟩
  calc (tMix H ε : ℝ) ≤ ((U1.t0 A L N + U1.sBlock c L * U1.jBlocks δ M ε : ℕ) : ℝ) := by
        exact_mod_cast hT
    _ ≤ _ := U1.time_le hA.le hL hc hδ hM0 hN hε hε2

/-! ### The state space bound from C1 -/

theorem log_card_omega_le {D : ℕ} (B : Margins D) :
    Real.log (Fintype.card (Ω B)) ≤ (B.N : ℝ) * Real.log B.N := by
  haveI := omega_nonempty B
  have hpos : (0 : ℝ) < Fintype.card (Ω B) := by exact_mod_cast Fintype.card_pos
  refine (Real.log_le_log hpos ?_).trans (U1.log_factorial_le B.N)
  exact_mod_cast card_omega_le_factorial B

/-- U2 specialized to a symmetric Markov kernel on `Ω B`. -/
theorem mixing_upper_omega {D : ℕ} (B : Margins D) {H : Kernel (Ω B)} (hM : IsMarkov H)
    (hS : IsSymm H) {L A M δ c ε : ℝ} (hA : 0 < A) (hL : 1 ≤ L) (hc : 0 ≤ c)
    (hδ : 0 ≤ δ) (hM0 : 0 ≤ M) (hN : 3 ≤ (B.N : ℝ)) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hdec : M1.Decay H L A M) (hcon : M1.Contracts H δ (U1.sBlock c L)) :
    HitExists H ε ∧
      tMix H ε ≤ U1.t0 A L B.N + U1.sBlock c L * U1.jBlocks δ M ε ∧
      (tMix H ε : ℝ) ≤ U1.coef A c δ M * L * Real.log (B.N / ε) := by
  haveI := omega_nonempty B
  exact mixing_upper hM hS hA hL hc hδ hM0 hN hε hε2 (log_card_omega_le B) hdec hcon

end DG.U2
