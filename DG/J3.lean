import DG.Z1
import DG.J2
import DG.J1
import DG.H4
import DG.I2
import DG.I1
import DG.C2
import DG.F1
import DG.B3

noncomputable section
namespace DG.J3
open I2
variable {D : ℕ} {B : Margins D}

/-- Lift a table density to the uniform law on matchings. -/
def liftF (f : Ω B → ℝ) (s : Matching B) :=
  W (X s) / Z B * f (X s)

private theorem lift_expect (f : Ω B → ℝ) :
    E (u B) (liftF f) = E π f := by
  rw [← C2.projected_ν_expectation_eq B f]
  unfold E
  exact Finset.sum_congr rfl fun s _ => by unfold liftF ν; ring

private theorem lift_nonneg {f : Ω B → ℝ} (hf : Density π f) (s : Matching B) :
    0 ≤ liftF f s :=
  mul_nonneg (div_nonneg (W_pos _).le (Z_pos _).le) (hf.1 _)

theorem entropy_lift_eq {f : Ω B → ℝ} (hf : Density π f) :
    Ent (u B) (liftF f) = Ent π f + E π (fun x => f x * Real.log (W x)) - Real.log (Z B) := by
  have hm := (lift_expect f).trans hf.2
  have he (s : Matching B) : liftF f s * Real.log (liftF f s) =
      liftF (fun x => f x * Real.log (f x)) s +
      liftF (fun x => f x * Real.log (W x)) s - Real.log (Z B) * liftF f s := by
    unfold liftF
    by_cases h : f (X s) = 0
    · simp [h]
    rw [Real.log_mul (div_pos (W_pos _) (Z_pos _)).ne' h,
      Real.log_div (W_pos _).ne' (Z_pos _).ne']
    ring
  simp only [Ent, hm, hf.2, Real.log_one, mul_zero, sub_zero, he]
  rw [M1.E_sub, F3.E_add, M1.E_const_mul, lift_expect, lift_expect, hm, mul_one]

theorem entropy_lift {f : Ω B → ℝ} (hf : Density π f) :
    Ent π f ≤ Ent (u B) (liftF f) + Z B := by
  rw [entropy_lift_eq hf]
  have h : 0 ≤ E π (fun x => f x * Real.log (W x)) :=
    I2.E_nonneg fun x => mul_nonneg (hf.1 x) (Real.log_nonneg (W_one_le x))
  linarith [Real.log_le_sub_one_of_pos (Z_pos B)]

private def r (s : Matching B) (y : Ω B) := W y / W (X s)

private theorem support (s : Matching B) (y : Ω B)
    (hy : 0 < pushforward X (S B s) y) : ∃ t, X t = y ∧ S B s t ≠ 0 := by
  by_contra h
  apply hy.ne'
  unfold pushforward
  apply Finset.sum_eq_zero
  intro t _
  split
  · next ht => exact not_ne_iff.mp fun hn => h ⟨t, ht, hn⟩
  · rfl

private theorem ind_eq (s t : Matching B) :
    J1.ind (r s) (X t) = if W (X t) ≠ W (X s) then (1 : ℝ) else 0 := by
  simp [J1.ind, r, div_eq_one_iff_eq (W_pos (X s)).ne', ite_not]

private theorem ind_mean (s : Matching B) :
    E (S B s) (fun t => J1.ind (r s) (X t)) = changeProb s := by
  simp only [E, ind_eq, changeProb]

private def err (f : Ω B → ℝ) (s : Matching B) :=
  E (S B s) fun t => ratio s t * f (X t) * (J1.ind (r s) (X t) + changeProb s)

private def A (D : ℕ) := max ((D : ℝ)^2) 2

private theorem local_bound (hD : 0 < D) (hn : 0 < n B) {f : Ω B → ℝ}
    (hf : Density π f) (s : Matching B) :
    Ent (S B s) (liftF f) ≤ W (X s) / Z B *
      ((D : ℝ)^2 * A D * Ent (Q B (X s)) f + (D : ℝ)^4 * err f s) := by
  have hw (y : Ω B) (hy : 0 < pushforward X (S B s) y) :
      ((D : ℝ)^2)⁻¹ ≤ r s y ∧ r s y ≤ (D : ℝ)^2 := by
    obtain ⟨t, rfl, ht⟩ := support s y hy
    exact ⟨inv_le_ratio hD ht, ratio_le hD ht⟩
  have h := J1.Ent_mul_le (D := (D : ℝ)) (C := A D) (by exact_mod_cast hD)
    (by unfold A; positivity) (pushforward_prob X _ (S_markov B s))
    (J2.Q_markov hn (X s)) hw hf.1 (I1.projected_S_le s)
  have he : liftF f = fun t => W (X s) / Z B * (r s (X t) * f (X t)) := by
    funext t
    unfold liftF r
    have hp := (W_pos (X s)).ne'
    have hz := (Z_pos B).ne'
    field_simp
    ring
  rw [he, F1.Ent_const_mul]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (W_pos _).le (Z_pos _).le)
  have hp (g : Ω B → ℝ) : Ent (pushforward X (S B s)) g =
      Ent (S B s) (fun t => g (X t)) := by
    simp only [Ent, E_pushforward]
  rw [hp, E_pushforward, E_pushforward, E_pushforward, ind_mean] at h
  have herr : err f s =
      E (S B s) (fun t => r s (X t) * f (X t) * J1.ind (r s) (X t)) +
      E (S B s) (fun t => r s (X t) * f (X t)) * changeProb s := by
    unfold err E
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by unfold ratio r; ring
  rw [herr]
  exact h

private def moment (f : Ω B → ℝ) := E π (fun x => f x * (T x : ℝ))

private theorem err_bound (hn : 0 < B.N) {f : Ω B → ℝ} (hf : Density π f) :
    E (ν B) (err f) ≤ (4 * moment f + (4 + 2 * (D : ℝ)^2)) / n B := by
  have h := add_le_add (first_sum_le hn hf.1) (second_sum_le hn hf.1)
  rw [E_affine, E_affine, hf.2] at h
  apply le_trans _ (h.trans_eq (by unfold moment; ring))
  apply le_of_eq
  simp only [err, E, Finset.mul_sum, ind_eq]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  ring

private def localEnt (f : Ω B → ℝ) := E π (fun x => Ent (Q B x) f)

private theorem average_bound (hD : 0 < D) (hn : 0 < n B) {f : Ω B → ℝ}
    (hf : Density π f) :
    E (u B) (fun s => Ent (S B s) (liftF f)) ≤
      (D : ℝ)^2 * A D * localEnt f + (D : ℝ)^4 *
        ((4 * moment f + (4 + 2 * (D : ℝ)^2)) / n B) := by
  let g := fun s : Matching B =>
    (D : ℝ)^2 * A D * Ent (Q B (X s)) f + (D : ℝ)^4 * err f s
  calc
    _ ≤ E (u B) (fun s => W (X s) / Z B * g s) :=
      F3.E_mono (u_prob B).1 (local_bound hD hn hf)
    _ = E (ν B) g := by
      unfold E
      exact Finset.sum_congr rfl fun s _ => by unfold ν; ring
    _ = (D : ℝ)^2 * A D * localEnt f + (D : ℝ)^4 * E (ν B) (err f) := by
      unfold g localEnt
      rw [F3.E_add, M1.E_const_mul, M1.E_const_mul,
        C2.projected_ν_expectation_eq B (fun x => Ent (Q B x) f)]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (err_bound (by unfold n at hn; exact_mod_cast hn) hf) (by positivity))

private theorem collect_bound {d a m N e t : ℝ}
    (ha : 0 ≤ a) (hm : 0 ≤ m) (hn : 0 < N) (he : 0 ≤ e) (ht : 0 ≤ t) :
    2 * N * (d^2 * a * e + d^4 * ((4 * t + (4 + 2 * d^2)) / N)) + m ≤
      (2 * d^2 * a + 2 * d^4 * (4 + 2 * d^2) + m) * N * e +
      (2 * d^2 * a + 2 * d^4 * (4 + 2 * d^2) + m) * (1 + t) := by
  rw [mul_add (2 * N), show 2 * N * (d^4 * ((4 * t + (4 + 2 * d^2)) / N)) =
    2 * d^4 * (4 * t + (4 + 2 * d^2)) by field_simp; ring]
  have h₁ : 0 ≤ (2 * d^4 * (4 + 2 * d^2) + m) * N * e := by positivity
  have h₂ : 0 ≤ 2 * d^2 * a * (1 + t) := by positivity
  have h₃ : 0 ≤ (4 * d^6 + m) * t := by positivity
  linarith only [h₁, h₂, h₃]

private theorem localEst (hD : 0 < D) (hn : 0 < n B) {M : ℝ} (hZ : Z B ≤ M) :
    J2.LocalEst B (2 * (D : ℝ)^2 * A D + 2 * (D : ℝ)^4 * (4 + 2 * (D : ℝ)^2) + M) := by
  intro f hf
  have he : 0 ≤ localEnt f := F1.E_nonneg (omega_uniform_prob B).1
    fun x => F1.Ent_nonneg (J2.Q_markov hn x) hf.1
  have ht : 0 ≤ moment f := F1.E_nonneg (omega_uniform_prob B).1
    fun x => mul_nonneg (hf.1 x) (by positivity)
  have hs : 0 ≤ E (u B) (fun s => Ent (S B s) (liftF f)) :=
    F1.E_nonneg (u_prob B).1 fun s => F1.Ent_nonneg (S_markov B s) (lift_nonneg hf)
  have hN : (↑(B.N - 1) : ℝ) ≤ n B := by unfold n; exact_mod_cast Nat.sub_le B.N 1
  apply (entropy_lift hf).trans
  apply (add_le_add (H4.Ent_le _ (lift_nonneg hf)) hZ).trans
  apply (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hN (by norm_num : (0 : ℝ) ≤ 2))
    (average_bound hD hn hf) hs (by positivity)) (le_refl M)).trans
  exact collect_bound (d := D) (a := A D) (by unfold A; positivity)
    ((Z_pos B).le.trans hZ) hn he ht

theorem localEst_family (D : ℕ) (hD : 0 < D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ B : Margins D, N₀ ≤ B.N → J2.LocalEst B C := by
  obtain ⟨b, hb⟩ := exists_nat_gt (2 * (8 * (D : ℝ)^4) * ((D : ℝ) + (D : ℝ)^2))
  refine ⟨2 * (D : ℝ)^2 * A D + 2 * (D : ℝ)^4 * (4 + 2 * (D : ℝ)^2) +
    2 * (D : ℝ)^b, by unfold A; positivity, 4 * D^3, ?_⟩
  intro B hN
  exact localEst hD (J2.n_pos_of hD hN) (Z_le_const b hD hN hb)

theorem decayFamily (D : ℕ) (hD : 0 < D) : Z1.DecayFamily D := by
  obtain ⟨C, hC, N₀, h⟩ := localEst_family D hD
  obtain ⟨a, ha, m, hm, hdec⟩ := J2.decay_exists D hD hC N₀ h
  exact ⟨a, m, zero_lt_one.trans_le ha, hm.le, hdec⟩

end DG.J3
