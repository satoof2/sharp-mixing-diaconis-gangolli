import DG.Core
import DG.D1
import DG.F1
import DG.F3
import Mathlib.Tactic

noncomputable section
set_option linter.unusedSectionVars false
open scoped BigOperators

namespace DG.M1
open DG

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Entropy decay of a kernel with constants `L, A, M`. -/
def Decay (H : Kernel α) (L A M : ℝ) : Prop :=
  ∀ f : α → ℝ, (∀ x, 0 ≤ f x) → ∀ t : ℕ,
    Ent π (act (powK H t) f) ≤ Real.exp (-(t : ℝ) / (A * L)) * Ent π f + M * E π f

/-- Bounded-entropy densities overlap with the uniform law after `s` steps. -/
def Overlap (H : Kernel α) (U : ℝ) (s : ℕ) : Prop :=
  ∀ f : α → ℝ, Density π f → Ent π f ≤ U →
    E π (fun x => |act (powK H s) f x - 1|) / 2 ≤ 3 / 16

/-- One block of `s` steps contracts `Φ δ` on equal-mass pairs. -/
def Contracts (H : Kernel α) (δ : ℝ) (s : ℕ) : Prop :=
  ∀ f g : α → ℝ, EqualMass π f g →
    Φ δ (fun x => max (act (powK H s) (fun y => f y - g y) x) 0)
        (fun x => max (-act (powK H s) (fun y => f y - g y) x) 0)
      ≤ 3 / 4 * Φ δ f g

/-- The constant `B = 2M + 2 log 2`. -/
def Bc (M : ℝ) : ℝ := 2 * M + 2 * Real.log 2
/-- `δ = 1 / (8 (1 + B))`. -/
def δc (M : ℝ) : ℝ := 1 / (8 * (1 + Bc M))
/-- `U = 2 / δ`. -/
def Uc (M : ℝ) : ℝ := 2 / δc M

/-! ### Elementary facts on `E` and `act` -/

theorem prob_π [Nonempty α] : Prob (π : α → ℝ) := by
  refine ⟨fun x => by unfold π; positivity, ?_⟩
  have hc : (Fintype.card α : ℝ) ≠ 0 := by
    have := Fintype.card_pos (α := α); positivity
  simp [π, Finset.sum_const, Finset.card_univ, hc]

theorem E_sub (μ f g : α → ℝ) : E μ (fun x => f x - g x) = E μ f - E μ g := by
  unfold E; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem E_const_mul (μ f : α → ℝ) (c : ℝ) : E μ (fun x => c * f x) = c * E μ f := by
  unfold E; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem act_sub (H : Kernel α) (f g : α → ℝ) (x : α) :
    act H (fun y => f y - g y) x = act H f x - act H g x := by
  simp [act, E_sub]

theorem act_const_mul (H : Kernel α) (f : α → ℝ) (c : ℝ) (x : α) :
    act H (fun y => c * f y) x = c * act H f x := by
  simp [act, E_const_mul]

theorem act_nonneg {H : Kernel α} (hH : IsMarkov H) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x)
    (x : α) : 0 ≤ act H f x :=
  F3.E_nonneg (hH x).1 hf

theorem exp_le_quarter {A L : ℝ} (hAL : 0 < A * L) {s : ℕ}
    (hs : A * L * Real.log 4 ≤ s) : Real.exp (-(s : ℝ) / (A * L)) ≤ 1 / 4 := by
  have h1 : Real.log 4 ≤ (s : ℝ) / (A * L) := by
    rw [le_div_iff₀ hAL]; linarith
  have h2 : -(s : ℝ) / (A * L) ≤ -Real.log 4 := by
    rw [neg_div]; linarith
  calc Real.exp (-(s : ℝ) / (A * L)) ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr h2
    _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

/-! ### The contraction -/

/-- Contraction with general constants `δ, U` satisfying `δ B ≤ 1/8` and `2 ≤ U δ`. -/
theorem contracts_of {H : Kernel α} [Nonempty α] (hM : IsMarkov H)
    (hDS : D1.IsDoublyStochastic H) {L A M δ U : ℝ} (hAL : 0 < A * L)
    (hdec : Decay H L A M) {s : ℕ} (hs : A * L * Real.log 4 ≤ s)
    (hov : Overlap H U s) (hδ : 0 ≤ δ) (hδB : δ * Bc M ≤ 1 / 8) (hUδ : 2 ≤ U * δ) :
    Contracts H δ s := by
  intro f g ⟨hf, hg, hfg⟩
  have hπ : Prob (π : α → ℝ) := prob_π
  have hMs : IsMarkov (powK H s) := D1.isMarkov_powK hM s
  set P : (α → ℝ) → α → ℝ := fun h => act (powK H s) h with hP
  set u₁ := P f with hu₁
  set u₂ := P g with hu₂
  set m := E π f with hm
  have hu₁0 : ∀ x, 0 ≤ u₁ x := act_nonneg hMs hf
  have hu₂0 : ∀ x, 0 ≤ u₂ x := act_nonneg hMs hg
  have hEu₁ : E π u₁ = m := D1.E_π_act_powK hDS s f
  have hEu₂ : E π u₂ = m := by rw [hfg]; exact D1.E_π_act_powK hDS s g
  have hv : ∀ x, act (powK H s) (fun y => f y - g y) x = u₁ x - u₂ x :=
    act_sub _ f g
  simp only [hv]
  set vp : α → ℝ := fun x => max (u₁ x - u₂ x) 0 with hvp
  set vm : α → ℝ := fun x => max (-(u₁ x - u₂ x)) 0 with hvm
  have hm0 : 0 ≤ m := F3.E_nonneg hπ.1 hf
  -- entropies of the inputs
  have hEf : 0 ≤ Ent π f := F1.Ent_nonneg hπ hf
  have hEg : 0 ≤ Ent π g := F1.Ent_nonneg hπ hg
  set J := Ent π f + Ent π g with hJ
  have hJ0 : 0 ≤ J := add_nonneg hEf hEg
  -- decay over one block
  have hq := exp_le_quarter hAL hs
  have hd₁ : Ent π u₁ ≤ Ent π f / 4 + M * m := by
    have h1 := hdec f hf s
    have h2 := mul_le_mul_of_nonneg_right hq hEf
    linarith
  have hd₂ : Ent π u₂ ≤ Ent π g / 4 + M * m := by
    have h1 := hdec g hg s
    rw [← hfg] at h1
    have h2 := mul_le_mul_of_nonneg_right hq hEg
    linarith
  -- cancelling the common part
  have hsplit : ∀ (a b : α → ℝ), (∀ x, 0 ≤ a x) → (∀ x, 0 ≤ b x) → E π a = m →
      Ent π (fun x => max (a x - b x) 0) ≤ Ent π a + m * Real.log 2 := by
    intro a b ha hb hEa
    have hle : ∀ x, max (a x - b x) 0 ≤ a x := fun x =>
      max_le (by linarith [hb x]) (ha x)
    have h1 := F3.Ent_split_sub_le hπ.1 (fun x => le_max_right (a x - b x) 0) hle
    have h2 : 0 ≤ Ent π (fun x => a x - max (a x - b x) 0) :=
      F1.Ent_nonneg hπ fun x => sub_nonneg.mpr (hle x)
    rw [hEa] at h1; linarith
  have hEp : Ent π vp ≤ Ent π u₁ + m * Real.log 2 := hsplit u₁ u₂ hu₁0 hu₂0 hEu₁
  have hEm : Ent π vm ≤ Ent π u₂ + m * Real.log 2 := by
    have := hsplit u₂ u₁ hu₂0 hu₁0 hEu₂
    have e : (fun x => max (u₂ x - u₁ x) 0) = vm := by
      funext x; simp only [hvm, neg_sub]
    rwa [e] at this
  have hJ' : Ent π vp + Ent π vm ≤ J / 4 + Bc M * m := by
    have e : Bc M * m = 2 * (M * m) + 2 * (m * Real.log 2) := by unfold Bc; ring
    rw [e]; linarith
  -- new mass
  have hvp_eq : ∀ x, vp x = (|u₁ x - u₂ x| + (u₁ x - u₂ x)) / 2 := by
    intro x; simp only [hvp]
    rcases le_total 0 (u₁ x - u₂ x) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  have hmass : E π vp = E π (fun x => |u₁ x - u₂ x|) / 2 := by
    have e : vp = fun x => (1 / 2) * (|u₁ x - u₂ x| + (u₁ x - u₂ x)) := by
      funext x; rw [hvp_eq]; ring
    rw [e, E_const_mul, F3.E_add, E_sub, hEu₁, hEu₂]; ring
  have hm'le : E π vp ≤ m := by
    rw [← hEu₁]
    exact F3.E_mono hπ.1 fun x => max_le (by linarith [hu₂0 x]) (hu₁0 x)
  have hm'0 : 0 ≤ E π vp := F3.E_nonneg hπ.1 fun x => le_max_right _ _
  show E π vp + δ * (Ent π vp + Ent π vm) ≤ 3 / 4 * (E π f + δ * (Ent π f + Ent π g))
  rw [← hm, ← hJ]
  clear_value J m
  have hδJ' : δ * (Ent π vp + Ent π vm) ≤ δ * J / 4 + δ * Bc M * m := by
    have h := mul_le_mul_of_nonneg_left hJ' hδ
    have e : δ * (J / 4 + Bc M * m) = δ * J / 4 + δ * Bc M * m := by ring
    linarith
  have hδBm : δ * Bc M * m ≤ m / 8 := by
    have h := mul_le_mul_of_nonneg_right hδB hm0
    linarith
  have hδJ0 : 0 ≤ δ * J := mul_nonneg hδ hJ0
  by_cases hcase : 0 < m ∧ J ≤ U * m
  · obtain ⟨hmpos, hJU⟩ := hcase
    -- overlap applied to f/m and g/m
    have hov' : ∀ (a : α → ℝ), (∀ x, 0 ≤ a x) → E π a = m → Ent π a ≤ U * m →
        E π (fun x => |P a x - m|) ≤ 3 * m / 8 := by
      intro a ha hEa hEnt
      have hmi : 0 < m⁻¹ := inv_pos.mpr hmpos
      have hdens : Density π (fun x => m⁻¹ * a x) :=
        ⟨fun x => mul_nonneg hmi.le (ha x), by
          rw [E_const_mul, hEa, inv_mul_cancel₀ hmpos.ne']⟩
      have hent : Ent π (fun x => m⁻¹ * a x) ≤ U := by
        rw [F1.Ent_const_mul]
        calc m⁻¹ * Ent π a ≤ m⁻¹ * (U * m) := mul_le_mul_of_nonneg_left hEnt hmi.le
          _ = U := by field_simp
      have h := hov _ hdens hent
      have e : (fun x => |act (powK H s) (fun y => m⁻¹ * a y) x - 1|) =
          fun x => m⁻¹ * |P a x - m| := by
        funext x
        rw [act_const_mul]
        have : m⁻¹ * P a x - 1 = m⁻¹ * (P a x - m) := by field_simp
        rw [this, abs_mul, abs_of_pos hmi]
      rw [e, E_const_mul] at h
      have : E π (fun x => |P a x - m|) = m * (m⁻¹ * E π fun x => |P a x - m|) := by
        field_simp
      have hX : m⁻¹ * E π (fun x => |P a x - m|) ≤ 3 / 8 := by linarith
      rw [this]
      calc m * (m⁻¹ * E π fun x => |P a x - m|) ≤ m * (3 / 8) :=
            mul_le_mul_of_nonneg_left hX hmpos.le
        _ = 3 * m / 8 := by ring
    have h1 : E π (fun x => |u₁ x - m|) ≤ 3 * m / 8 := hov' f hf hm.symm (by linarith)
    have h2 : E π (fun x => |u₂ x - m|) ≤ 3 * m / 8 := hov' g hg hfg.symm (by linarith)
    have htri : E π (fun x => |u₁ x - u₂ x|) ≤
        E π (fun x => |u₁ x - m|) + E π (fun x => |u₂ x - m|) := by
      rw [← F3.E_add]
      exact F3.E_mono hπ.1 fun x => by
        have := abs_sub_le (u₁ x) m (u₂ x)
        rw [abs_sub_comm m (u₂ x)] at this; exact this
    have hm' : E π vp ≤ 3 * m / 8 := by
      rw [hmass]; linarith
    linarith
  · have hkey : 3 * m / 4 ≤ δ * J := by
      rcases hm0.eq_or_lt with h0 | hpos
      · rw [← h0]; linarith
      · have hJU : U * m < J := lt_of_not_le fun hc => hcase ⟨hpos, hc⟩
        have h1 : δ * (U * m) ≤ δ * J := mul_le_mul_of_nonneg_left hJU.le hδ
        have h2 := mul_le_mul_of_nonneg_right hUδ hpos.le
        have e : δ * (U * m) = U * δ * m := by ring
        linarith
    linarith

theorem Bc_nonneg {M : ℝ} (hM : 0 ≤ M) : 0 ≤ Bc M := by
  unfold Bc; have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); linarith

theorem δc_pos {M : ℝ} (hM : 0 ≤ M) : 0 < δc M := by
  unfold δc; have := Bc_nonneg hM; positivity

theorem δc_mul_Bc_le {M : ℝ} (hM : 0 ≤ M) : δc M * Bc M ≤ 1 / 8 := by
  have hB := Bc_nonneg hM
  unfold δc
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem Uc_mul_δc {M : ℝ} (hM : 0 ≤ M) : Uc M * δc M = 2 := by
  unfold Uc; field_simp [(δc_pos hM).ne']

/-- M1: decay and overlap give the contraction with `δ = δc M`, `U = Uc M`. -/
theorem contracts {H : Kernel α} [Nonempty α] (hM : IsMarkov H)
    (hDS : D1.IsDoublyStochastic H) {L A M : ℝ} (hAL : 0 < A * L) (hM0 : 0 ≤ M)
    (hdec : Decay H L A M) {s : ℕ} (hs : A * L * Real.log 4 ≤ s)
    (hov : Overlap H (Uc M) s) : Contracts H (δc M) s :=
  contracts_of hM hDS hAL hdec hs hov (δc_pos hM0).le (δc_mul_Bc_le hM0)
    (Uc_mul_δc hM0).ge

end DG.M1
