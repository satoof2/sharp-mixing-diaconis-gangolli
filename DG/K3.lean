import DG.Z1
import DG.H4
import DG.I2

noncomputable section
open scoped BigOperators
namespace DG.K3
open DG

variable {D : ℕ} {B : Margins D}

/-! ### Variance with an arbitrary centre -/

theorem E_sq_center {X : Type} [Fintype X] {v : X → ℝ} (hv : Prob v) (f : X → ℝ) :
    E v (fun x => (E v f - f x) ^ 2) = Var v f := by
  unfold Var E
  simp_rw [show ∀ x, v x * ((∑ y, v y * f y) - f x) ^ 2 =
    v x * (∑ y, v y * f y) ^ 2 - 2 * (∑ y, v y * f y) * (v x * f x) + v x * f x ^ 2
    from fun x => by ring]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, hv.2]
  ring

theorem E_mono {X : Type} [Fintype X] {v : X → ℝ} (hv : ∀ x, 0 ≤ v x)
    {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : E v f ≤ E v g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hv x)

theorem E_nonneg {X : Type} [Fintype X] {v : X → ℝ} (hv : ∀ x, 0 ≤ v x)
    {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ E v f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hv x) (h x)

/-! ### Step 1–2: from `π` on tables to `u` on matchings -/

theorem ν_le_mul_u (σ : Matching B) : ν B σ ≤ W (X σ) * u B σ := by
  have hu : 0 ≤ u B σ := (u_prob B).1 σ
  unfold ν
  rw [div_le_iff₀ (Z_pos B)]
  calc
    u B σ * W (X σ) = W (X σ) * u B σ * 1 := by ring
    _ ≤ W (X σ) * u B σ * Z B :=
      mul_le_mul_of_nonneg_left (Z_one_le B) (mul_nonneg (W_pos (X σ)).le hu)

theorem u_le_Z_mul_ν (σ : Matching B) : u B σ ≤ Z B * ν B σ := by
  have hu : 0 ≤ u B σ := (u_prob B).1 σ
  have hZ := Z_pos B
  unfold ν
  rw [mul_div_cancel₀ _ (ne_of_gt hZ)]
  nlinarith [W_one_le (X σ)]

theorem var_pi_le {M a k : ℝ} (hW : E π (fun x : Ω B => W x) ≤ M)
    (hk : 1 ≤ k) (h : Ω B → ℝ) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ a) :
    Var π h ≤ k * Var (u B) (fun σ => h (X σ)) + M * a ^ 2 / k := by
  set g : Matching B → ℝ := fun σ => h (X σ)
  set b := E (u B) g
  have hk0 : 0 < k := lt_of_lt_of_le one_pos hk
  have hb0 : 0 ≤ b := E_nonneg (u_prob B).1 fun σ => (hh _).1
  have hba : b ≤ a := by
    calc b ≤ E (u B) (fun _ => a) := E_mono (u_prob B).1 fun σ => (hh _).2
      _ = a := by unfold E; rw [← Finset.sum_mul, (u_prob B).2, one_mul]
  have hsq : ∀ σ, (b - g σ) ^ 2 ≤ a ^ 2 := by
    intro σ
    have h1 := (hh (X σ)).1
    have h2 := (hh (X σ)).2
    change (b - h (X σ)) ^ 2 ≤ a ^ 2
    nlinarith
  have step1 : Var π h ≤ E π (fun x => (b - h x) ^ 2) :=
    H4.Var_le_center (omega_uniform_prob B) h b
  have step2 : E π (fun x => (b - h x) ^ 2) = E (ν B) (fun σ => (b - g σ) ^ 2) :=
    (C2.projected_ν_expectation_eq B (fun x => (b - h x) ^ 2)).symm
  have term : ∀ σ, ν B σ * (b - g σ) ^ 2 ≤
      k * (u B σ * (b - g σ) ^ 2) + a ^ 2 / k * (ν B σ * W (X σ)) := by
    intro σ
    have hν : 0 ≤ ν B σ := (ν_prob B).1 σ
    have hu : 0 ≤ u B σ := (u_prob B).1 σ
    have hs : 0 ≤ (b - g σ) ^ 2 := sq_nonneg _
    have hw := W_pos (X σ)
    have hA : 0 ≤ k * (u B σ * (b - g σ) ^ 2) := by positivity
    have hB' : 0 ≤ a ^ 2 / k * (ν B σ * W (X σ)) := by positivity
    by_cases hWk : W (X σ) ≤ k
    · have : ν B σ ≤ k * u B σ :=
        (ν_le_mul_u σ).trans (mul_le_mul_of_nonneg_right hWk hu)
      nlinarith
    · push_neg at hWk
      have e1 : ν B σ * (b - g σ) ^ 2 ≤ ν B σ * a ^ 2 :=
        mul_le_mul_of_nonneg_left (hsq σ) hν
      have e2 : ν B σ * a ^ 2 ≤ a ^ 2 / k * (ν B σ * W (X σ)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hk0]
        have : ν B σ * a ^ 2 * k ≤ ν B σ * a ^ 2 * W (X σ) :=
          mul_le_mul_of_nonneg_left hWk.le (by positivity)
        linarith
      linarith
  have step3 : E (ν B) (fun σ => (b - g σ) ^ 2) ≤
      k * E (u B) (fun σ => (b - g σ) ^ 2) + a ^ 2 / k * E (ν B) (fun σ => W (X σ)) := by
    unfold E
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ => term σ
  have step4 : E (ν B) (fun σ => W (X σ)) ≤ M :=
    (C2.projected_ν_expectation_eq B (fun x => W x)).le.trans hW
  have step5 : E (u B) (fun σ => (b - g σ) ^ 2) = Var (u B) g := E_sq_center (u_prob B) g
  rw [step5] at step3
  have hak : 0 ≤ a ^ 2 / k := by positivity
  have : a ^ 2 / k * E (ν B) (fun σ => W (X σ)) ≤ M * a ^ 2 / k := by
    calc a ^ 2 / k * E (ν B) (fun σ => W (X σ)) ≤ a ^ 2 / k * M :=
          mul_le_mul_of_nonneg_left step4 hak
      _ = M * a ^ 2 / k := by ring
  linarith

/-! ### Step 3: the slot Dirichlet form against `Q` -/

/-- Local `Q` energy at a table. -/
def localQ (h : Ω B → ℝ) (x : Ω B) : ℝ := ∑ y, Q B x y * (h x - h y) ^ 2

theorem Q_nonneg (B : Margins D) (x y : Ω B) : 0 ≤ Q B x y := by
  unfold Q KF
  split_ifs with h1 h2
  · subst h1
    by_cases hn : B.N = 0
    · simp [n, hn, B3.degree_le, sq]
    · have hn' : 0 < n B := by unfold n; exact_mod_cast Nat.pos_of_ne_zero hn
      have hl := B3.KF_lazy (B := B) x (F := n B ^ 2) (by positivity) le_rfl
      unfold KF at hl
      rw [if_pos rfl] at hl
      linarith
  · positivity
  · exact le_refl 0

theorem localQ_nonneg (h : Ω B → ℝ) (x : Ω B) : 0 ≤ localQ h x :=
  Finset.sum_nonneg fun y _ => mul_nonneg (Q_nonneg B x y) (sq_nonneg _)

theorem slot_local_le (h : Ω B → ℝ) (σ : Matching B) :
    ∑ τ, S B σ τ * (h (X σ) - h (X τ)) ^ 2 ≤ max ((D : ℝ) ^ 2) 2 * localQ h (X σ) := by
  have he := E_pushforward X (S B σ) (fun y => (h (X σ) - h y) ^ 2)
  unfold E at he
  rw [← he, localQ, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (I1.projected_S_le σ y) (sq_nonneg _)

theorem E_pi_localQ (h : Ω B → ℝ) : E π (localQ h) = 2 * Dir (Q B) h := by
  unfold E Dir localQ
  rw [mul_div_cancel₀ _ (two_ne_zero)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

theorem dir_S_le {M : ℝ} (hW : E π (fun x : Ω B => W x) ≤ M) (h : Ω B → ℝ) :
    Dir (S B) (fun σ => h (X σ)) ≤ M * max ((D : ℝ) ^ 2) 2 * Dir (Q B) h := by
  set A := max ((D : ℝ) ^ 2) 2
  have hA : 0 ≤ A := le_trans (by norm_num) (le_max_right _ _)
  have hZ : Z B ≤ M := (C2.Z_bounds B).2.trans hW
  have hD : Dir (S B) (fun σ => h (X σ)) =
      (∑ σ, u B σ * ∑ τ, S B σ τ * (h (X σ) - h (X τ)) ^ 2) / 2 := by
    unfold Dir
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [u]; ring
  have h1 : (∑ σ, u B σ * ∑ τ, S B σ τ * (h (X σ) - h (X τ)) ^ 2) ≤
      ∑ σ, u B σ * (A * localQ h (X σ)) :=
    Finset.sum_le_sum fun σ _ =>
      mul_le_mul_of_nonneg_left (slot_local_le h σ) ((u_prob B).1 σ)
  have h2 : ∑ σ, u B σ * (A * localQ h (X σ)) ≤
      ∑ σ, Z B * ν B σ * (A * localQ h (X σ)) :=
    Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_right (u_le_Z_mul_ν σ)
      (mul_nonneg hA (localQ_nonneg h _))
  have h3 : ∑ σ, Z B * ν B σ * (A * localQ h (X σ)) = Z B * A * (2 * Dir (Q B) h) := by
    rw [← E_pi_localQ, ← C2.projected_ν_expectation_eq B (localQ h)]
    unfold E
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  have hDQ : 0 ≤ Dir (Q B) h := by
    have := E_pi_localQ h
    have h0 : 0 ≤ E π (localQ h) := E_nonneg (fun x => by unfold π; positivity)
      (localQ_nonneg h)
    linarith
  have h4 : Z B * A * (2 * Dir (Q B) h) ≤ M * A * (2 * Dir (Q B) h) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hZ hA) (by positivity)
  rw [hD]
  linarith

/-! ### Step 4: `N Dir_Q = L Dir_KF` -/

theorem n_dir_Q (hN : 0 < B.N) {F : ℝ} (hF : 0 < F) (h : Ω B → ℝ) :
    n B * Dir (Q B) h = L B F * Dir (KF B F) h := by
  have hn : 0 < n B := by unfold n; exact_mod_cast hN
  unfold Dir
  rw [mul_div_assoc', mul_div_assoc']
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases ha : Adj x y
    · rw [Q, B3.KF_adj ha, B3.KF_adj ha, L]
      field_simp
      ring
    · simp [Q, KF, hxy, ha]

/-! ### Step 5: the weak variance bound for `KF` -/

theorem weakVar_KF {D : ℕ} (hD : 0 < D) (B : Margins D)
    (hN : 4 * D ^ 3 ≤ B.N) {F M : ℝ} (hF : n B ^ 2 ≤ F)
    (hM : 1 ≤ M) (hW : E π (fun x : Ω B => W x) ≤ M) :
    K2.WeakVar (KF B F) (4 * M * max ((D : ℝ)^2) 2) (L B F) := by
  intro a k ha hk h hh
  set A := max ((D : ℝ) ^ 2) 2
  have hA2 : 2 ≤ A := le_max_right _ _
  have hN0 : 0 < B.N := lt_of_lt_of_le (by positivity) hN
  have hn : 0 < n B := by unfold n; exact_mod_cast hN0
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hF
  have hk0 : 0 < k := lt_of_lt_of_le one_pos hk
  have v1 := var_pi_le hW hk h hh
  have v2 := H4.Var_le (B := B) (fun σ => h (X σ))
  have v3 := dir_S_le hW h
  have v4 := n_dir_Q hN0 hF0 h
  have hNn : (B.N : ℝ) = n B := rfl
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  have chain : Var (u B) (fun σ => h (X σ)) ≤ 4 * M * A * L B F * Dir (KF B F) h := by
    calc Var (u B) (fun σ => h (X σ))
          ≤ 4 * (B.N : ℝ) * Dir (S B) (fun σ => h (X σ)) := v2
      _ ≤ 4 * (B.N : ℝ) * (M * A * Dir (Q B) h) :=
          mul_le_mul_of_nonneg_left v3 (by positivity)
      _ = 4 * M * A * (n B * Dir (Q B) h) := by rw [hNn]; ring
      _ = 4 * M * A * L B F * Dir (KF B F) h := by rw [v4]; ring
  have last : M * a ^ 2 / k ≤ 4 * M * A * a ^ 2 / k := by
    apply div_le_div_of_nonneg_right _ hk0.le
    have : M ≤ 4 * M * A := by nlinarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg a)
  calc Var π h ≤ k * Var (u B) (fun σ => h (X σ)) + M * a ^ 2 / k := v1
    _ ≤ k * (4 * M * A * L B F * Dir (KF B F) h) + 4 * M * A * a ^ 2 / k := by
        have := mul_le_mul_of_nonneg_left chain hk0.le
        linarith
    _ = 4 * M * A * k * L B F * Dir (KF B F) h + 4 * M * A * a ^ 2 / k := by ring

/-! ### Step 6: uniform constants depending on `D` only -/

/-- Exponent `b₀ > 16 D⁴ (D + D²)`. -/
def b0 (D : ℕ) : ℕ := ⌊2 * (8 * (D : ℝ) ^ 4) * ((D : ℝ) + (D : ℝ) ^ 2)⌋₊ + 1

/-- `M = 2 D^{b₀}`. -/
def MK (D : ℕ) : ℝ := 2 * (D : ℝ) ^ b0 D

theorem b0_gt (D : ℕ) : 2 * (8 * (D : ℝ) ^ 4) * ((D : ℝ) + (D : ℝ) ^ 2) < b0 D := by
  unfold b0
  push_cast
  exact Nat.lt_floor_add_one _

theorem one_le_MK (hD : 0 < D) : 1 ≤ MK D := by
  unfold MK
  have : (1 : ℝ) ≤ (D : ℝ) ^ b0 D := one_le_pow₀ (by exact_mod_cast hD)
  linarith

theorem E_W_le_MK (hD : 0 < D) (B : Margins D) (hN : 4 * D ^ 3 ≤ B.N) :
    E π (fun x : Ω B => W x) ≤ MK D :=
  (I2.E_π_mono I2.W_le_pow_T).trans
    (I2.E_pow_T_le (D : ℝ) (b0 D) (by exact_mod_cast hD) hD hN (b0_gt D))

theorem weakVarFamily (D : ℕ) (hD : 0 < D) : Z1.WeakVarFamily D := by
  refine ⟨4 * MK D * max ((D : ℝ) ^ 2) 2, ?_, 4 * D ^ 3, ?_⟩
  · have hM := one_le_MK hD
    have hA : (2 : ℝ) ≤ max ((D : ℝ) ^ 2) 2 := le_max_right _ _
    nlinarith
  · intro B hN F hF
    exact weakVar_KF hD B hN hF (one_le_MK hD) (E_W_le_MK hD B hN)

end DG.K3
