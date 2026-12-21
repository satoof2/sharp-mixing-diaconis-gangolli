import DG.P2
import DG.Q1
import DG.O1
import DG.D2

noncomputable section
set_option linter.unusedSectionVars false
open scoped BigOperators
namespace DG.Q2
open DG

variable {D : ℕ} {B : Margins D}

/-- Number of cells of `A` that are positive in `z`. -/
def posCount (A : Finset (Fin B.I × Fin B.J)) (z : Ω B) : ℕ :=
  (A.filter fun e => 0 < cell z e.1 e.2).card

/-- Equilibrium mean of the count: `Eπ Z = Σ_{e∈A} π(z_e > 0)`. -/
theorem sum_π_posCount (A : Finset (Fin B.I × Fin B.J)) :
    ∑ z : Ω B, π z * (posCount A z : ℝ) = ∑ e ∈ A, positiveCellMass B e.1 e.2 := by
  unfold posCount positiveCellMass
  simp only [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> simp

/-- Equilibrium Markov bound: `π(Z ≥ μ/2) ≤ 4D³/μ`. -/
theorem π_count_ge_le (hD : 0 < D) (h4 : 4 * D ^ 2 ≤ B.N)
    (A : Finset (Fin B.I × Fin B.J)) (hA : A.card ≤ B.N) {μ : ℝ} (hμ : 0 < μ) :
    ∑ z ∈ Finset.univ.filter (fun z : Ω B => ¬ (posCount A z : ℝ) < μ / 2), π z ≤
      4 * (D : ℝ) ^ 3 / μ := by
  have hπ : ∀ z : Ω B, 0 ≤ (π z : ℝ) := O1.π_nonneg
  calc ∑ z ∈ Finset.univ.filter (fun z : Ω B => ¬ (posCount A z : ℝ) < μ / 2), π z
      ≤ ∑ z ∈ Finset.univ.filter (fun z : Ω B => ¬ (posCount A z : ℝ) < μ / 2),
          π z * (2 * (posCount A z : ℝ) / μ) := by
        apply Finset.sum_le_sum; intro z hz
        have hz' := (Finset.mem_filter.1 hz).2
        push_neg at hz'
        have : 1 ≤ 2 * (posCount A z : ℝ) / μ := by
          rw [le_div_iff₀ hμ]; linarith
        nlinarith [hπ z]
    _ ≤ ∑ z : Ω B, π z * (2 * (posCount A z : ℝ) / μ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro z _ _; exact mul_nonneg (hπ z) (by positivity)
    _ = 2 / μ * ∑ z : Ω B, π z * (posCount A z : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
    _ ≤ 2 / μ * (2 * (D : ℝ) ^ 3) := by
        rw [sum_π_posCount]
        exact mul_le_mul_of_nonneg_left (O1.sum_mass_le hD h4 A hA) (by positivity)
    _ = 4 * (D : ℝ) ^ 3 / μ := by ring

theorem L_mul_q {F : ℝ} (hF : 0 < F) (hn : 0 < n B) : L B F * q B F = 1 := by
  unfold L q; field_simp

theorem one_div_F_eq {F : ℝ} (hn : 0 < n B) : 1 / F = q B F / n B := by
  unfold q; rw [div_div, mul_comm, ← div_div, div_self hn.ne']

/-- Lower bound on the distance at time `t` from an arbitrary start, by the
event that fewer than `μ/2` initially positive cells stay positive. -/
theorem dist_ge (hD : 0 < D) (h4 : 4 * D ^ 2 ≤ B.N) {F : ℝ} (hF : 0 < F)
    (hN : n B ^ 2 ≤ F) (hq : q B F ≤ 1 / 4) (x : Ω B) (t : ℕ) :
    let A := B2.posCells x
    let μ := (A.card : ℝ) * (1 - q B F) ^ t
    1 - 4 * (D : ℝ) ^ 3 / μ - (4 / μ +
        4 * (((1 - 2 * q B F + 1 / F + 3 * q B F ^ 2) / (1 - q B F) ^ 2) ^ t - 1)) ≤
      dist (KF B F) x t := by
  intro A μ
  letI : Nonempty (Ω B) := omega_nonempty B
  have hN0 : 0 < B.N := by
    have : 0 < D ^ 2 := pow_pos hD 2
    omega
  have hA : 0 < A.card := by
    have := B2.N_le_D_mul_posCells_card x
    rcases Nat.eq_zero_or_pos A.card with h | h
    · simp only [A] at h; rw [h, mul_zero] at this; omega
    · exact h
  have hμ : 0 < μ := mul_pos (by exact_mod_cast hA) (pow_pos (by linarith) t)
  have hx : ∀ e ∈ A, 0 < cell x e.1 e.2 := fun e he => B2.mem_posCells.1 he
  have hP := P2.event_bound hF hN hq x A hA hx t
  set S := Finset.univ.filter (fun z : Ω B =>
      ((A.filter fun e => 0 < cell z e.1 e.2).card : ℝ) < A.card * (1 - q B F) ^ t / 2)
  have hSc : ∑ z ∈ Finset.univ.filter (fun z : Ω B => ¬ (posCount A z : ℝ) < μ / 2), π z ≤
      4 * (D : ℝ) ^ 3 / μ := π_count_ge_le hD h4 A (B2.posCells_card_le x) hμ
  have hsplit : ∑ z ∈ S, (π z : ℝ) +
      ∑ z ∈ Finset.univ.filter (fun z : Ω B => ¬ (posCount A z : ℝ) < μ / 2), π z = 1 := by
    rw [← D2.sum_π (α := Ω B)]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hM : IsMarkov (KF B F) := B3.KF_markov hF hN
  have hd := D2.event_sub_le_dist' hM x t S
  linarith

/-- All-start lower bound for `KF B F` at an explicit threshold. -/
theorem tHit_gt (hD : 0 < D) {ε : ℝ} (hε : ε < 1) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hC : (4 + 4 * (D : ℝ) ^ 3) * D * Real.exp (1 - C₀) ≤ (1 - ε) / 3)
    (h4 : 4 * D ^ 2 ≤ B.N) (h16 : 4 ≤ B.N)
    (hlog : C₀ ≤ Real.log (n B)) (h2 : 2 * Real.log (n B) / n B ≤ 1)
    (hexp : 4 * (Real.exp (6 * Real.log (n B) / n B) - 1) ≤ (1 - ε) / 3)
    {F : ℝ} (hN : n B ^ 2 ≤ F) (hH : HitExists (KF B F) ε) (x : Ω B) :
    L B F * (Real.log (n B) - C₀) < (tHit (KF B F) x ε : ℝ) := by
  have hn4 : (4 : ℝ) ≤ n B := by rw [B2.n_eq]; exact_mod_cast h16
  have hn : 0 < n B := by linarith
  have hF : 0 < F := lt_of_lt_of_le (by positivity) hN
  have hq0 : 0 < q B F := by unfold q; positivity
  have hqn : q B F * n B ≤ 1 := by
    unfold q; rw [div_mul_eq_mul_div, div_le_one hF]; nlinarith
  have hq : q B F ≤ 1 / 4 := by
    have : q B F * 4 ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hn4 hq0.le) hqn
    linarith
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  set A := B2.posCells x
  have hm : n B / D ≤ (A.card : ℝ) := by
    rw [div_le_iff₀ hDr, B2.n_eq]
    have := B2.N_le_D_mul_posCells_card x
    have : (B.N : ℝ) ≤ D * A.card := by exact_mod_cast this
    linarith
  obtain ⟨_, _, _, hnum, hlt⟩ := Q1.numeric_bound (η := 1 - ε) hn hq0 hq hqn
    (L_mul_q hF hn) hDr hm hC₀ hC hlog h2 hexp
  set t := ⌊L B F * (Real.log (n B) - C₀)⌋₊
  have hdist := dist_ge hD h4 hF hN hq x t
  simp only at hdist
  rw [one_div_F_eq hn] at hdist
  have hgt : ε < dist (KF B F) x t := by
    linarith
  have hM : IsMarkov (KF B F) := B3.KF_markov hF hN
  have hDS : D1.IsDoublyStochastic (KF B F) := D1.doubly_of_symm hM (B3.KF_symm F)
  have h1 : t < tHit (KF B F) x ε := (D2.lt_tHit_iff hM hDS (hH x) t).2 hgt
  have h2' : ((t : ℕ) : ℝ) + 1 ≤ (tHit (KF B F) x ε : ℝ) := by exact_mod_cast h1
  linarith

/-- All-start lower bound for the lazy kernel `K B`, in the form of `FixedStart`
with `HitExists` as an explicit argument. -/
theorem fixedStart_of_hit (D : ℕ) (hD : 0 < D) :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₁ : ℕ, ∀ B : Margins D, N₁ ≤ B.N →
        HitExists (K B) ε →
        ∀ x : Ω B, scale B * (Real.log (n B) - C) ≤ (tHit (K B) x ε : ℝ) := by
  intro ε _ hε
  obtain ⟨C₀, hC₀, hC, N₀, hN₀⟩ := Q1.exists_C₀_threshold D hε
  refine ⟨C₀, hC₀, max N₀ (max (4 * D ^ 2) (2 * D ^ 2 + 4)), ?_⟩
  intro B hB hH x
  have hBN₀ : N₀ ≤ B.N := le_trans (le_max_left _ _) hB
  have h4 : 4 * D ^ 2 ≤ B.N :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hB)
  have h2D : 2 * D ^ 2 + 4 ≤ B.N :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hB)
  obtain ⟨_, hlog, h2, hexp⟩ := hN₀ B.N hBN₀
  have hNsq : n B ^ 2 ≤ 4 * (R B : ℝ) := B2.n_sq_le_four_R hD (by omega)
  have := tHit_gt hD hε hC₀ hC h4 (by omega) hlog h2 hexp hNsq hH x
  have hsc : scale B = L B (4 * (R B : ℝ)) := rfl
  rw [hsc]
  exact this.le

end DG.Q2
