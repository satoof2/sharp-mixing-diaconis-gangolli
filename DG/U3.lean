import DG.Core
import DG.F1
import DG.F3
import DG.M1
import DG.E2
import Mathlib.Tactic

noncomputable section
set_option linter.unusedSectionVars false
open scoped BigOperators

namespace DG.U3
open DG

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Positive and negative parts -/

theorem pos_sub_neg (a : ℝ) : max a 0 - max (-a) 0 = a := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

theorem pos_add_neg (a : ℝ) : max a 0 + max (-a) 0 = |a| := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring

theorem max_mul_nonneg {c : ℝ} (hc : 0 ≤ c) (a : ℝ) : max (c * a) 0 = c * max a 0 := by
  rw [mul_max_of_nonneg _ _ hc, mul_zero]

theorem Φ_const_mul (δ c : ℝ) (f g : α → ℝ) :
    Φ δ (fun x => c * f x) (fun x => c * g x) = c * Φ δ f g := by
  unfold Φ
  rw [M1.E_const_mul, F1.Ent_const_mul, F1.Ent_const_mul]; ring

/-! ### Eigenvalue bound from the contraction -/

/-- For any mean-zero eigenpair with nonnegative eigenvalue, the contraction gives
`λ^s ≤ 3/4`. -/
theorem eigen_pow_le {H : Kernel α} {δ : ℝ} (hδ : 0 ≤ δ) {s : ℕ}
    (hcon : M1.Contracts H δ s) {h : α → ℝ} (hh : h ≠ 0) (hmean : E π h = 0)
    {lam : ℝ} (hlam : 0 ≤ lam) (he : ∀ x, act H h x = lam * h x) :
    lam ^ s ≤ 3 / 4 := by
  have hne : Nonempty α := by
    by_contra hc; exact hh (funext fun x => (hc ⟨x⟩).elim)
  have hπ : Prob (π : α → ℝ) := M1.prob_π
  set f : α → ℝ := fun x => max (h x) 0 with hf
  set g : α → ℝ := fun x => max (-h x) 0 with hg
  have hf0 : ∀ x, 0 ≤ f x := fun x => le_max_right _ _
  have hg0 : ∀ x, 0 ≤ g x := fun x => le_max_right _ _
  have hfg : (fun x => f x - g x) = h := funext fun x => pos_sub_neg (h x)
  have hEq : E π f = E π g := by
    have := M1.E_sub π f g
    rw [hfg, hmean] at this; linarith
  -- positivity of Φ
  have hsum : 0 < E π f + E π g := by
    rw [← F3.E_add]
    obtain ⟨x, hx⟩ : ∃ x, h x ≠ 0 := by
      by_contra hc; push_neg at hc; exact hh (funext hc)
    apply Finset.sum_pos' (fun y _ => mul_nonneg (hπ.1 y) (add_nonneg (hf0 y) (hg0 y)))
    refine ⟨x, Finset.mem_univ x, mul_pos ?_ ?_⟩
    · have := Fintype.card_pos (α := α); simp only [π]; positivity
    · show 0 < max (h x) 0 + max (-h x) 0
      rw [pos_add_neg]; exact abs_pos.mpr hx
  have hΦ : 0 < Φ δ f g := by
    have h1 := F1.Ent_nonneg hπ hf0
    have h2 := F1.Ent_nonneg hπ hg0
    unfold Φ
    have : 0 < E π f := by linarith
    have : 0 ≤ δ * (Ent π f + Ent π g) := mul_nonneg hδ (add_nonneg h1 h2)
    linarith
  -- the contraction applied to (h₊, h₋)
  have hc := hcon f g ⟨hf0, hg0, hEq⟩
  have hv : ∀ x, act (powK H s) (fun y => f y - g y) x = lam ^ s * h x := by
    intro x; rw [hfg]; exact E2.act_powK_eigen he s x
  simp only [hv] at hc
  have hls : 0 ≤ lam ^ s := pow_nonneg hlam s
  have e1 : (fun x => max (lam ^ s * h x) 0) = fun x => lam ^ s * f x :=
    funext fun x => max_mul_nonneg hls (h x)
  have e2 : (fun x => max (-(lam ^ s * h x)) 0) = fun x => lam ^ s * g x :=
    funext fun x => by rw [← mul_neg]; exact max_mul_nonneg hls (-h x)
  rw [e1, e2, Φ_const_mul] at hc
  exact le_of_mul_le_mul_right hc hΦ

/-- `0 ≤ λ` and `λ^s ≤ 3/4` give `s ≥ 1` and `1/(4s) ≤ 1 − λ`. -/
theorem gap_of_pow_le {lam : ℝ} (h0 : 0 ≤ lam) {s : ℕ}
    (hs : lam ^ s ≤ 3 / 4) : 0 < s ∧ 1 / (4 * (s : ℝ)) ≤ 1 - lam := by
  have hspos : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; norm_num at hs
    · exact h
  have hB := one_add_mul_le_pow (show (-2 : ℝ) ≤ lam - 1 by linarith) s
  rw [add_sub_cancel] at hB
  have hsr : (0 : ℝ) < s := by exact_mod_cast hspos
  refine ⟨hspos, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-! ### The second eigenvalue -/

section Lambda
variable [Nontrivial α] {H : Kernel α}

/-- U3: `λ₂^s ≤ 3/4` for a lazy symmetric Markov kernel contracting in blocks of `s`. -/
theorem lambdaTwo_pow_le (hM : IsMarkov H) (hS : ∀ x y, H x y = H y x)
    (hL : ∀ x, 1 / 2 ≤ H x x) {δ : ℝ} (hδ : 0 ≤ δ) {s : ℕ}
    (hcon : M1.Contracts H δ s) : lambdaTwo H ^ s ≤ 3 / 4 := by
  obtain ⟨h, hh, hm, he⟩ := E2.lambdaTwo_mem hM hS
  exact eigen_pow_le hδ hcon hh hm (E2.lambdaTwo_nonneg hM hS hL) he

/-- Spectral gap lower bound `1/(4s) ≤ 1 − λ₂`. -/
theorem gap_ge (hM : IsMarkov H) (hS : ∀ x y, H x y = H y x)
    (hL : ∀ x, 1 / 2 ≤ H x x) {δ : ℝ} (hδ : 0 ≤ δ) {s : ℕ}
    (hcon : M1.Contracts H δ s) : 0 < s ∧ 1 / (4 * (s : ℝ)) ≤ 1 - lambdaTwo H :=
  gap_of_pow_le (E2.lambdaTwo_nonneg hM hS hL)
    (lambdaTwo_pow_le hM hS hL hδ hcon)

/-- The gap is positive: `λ₂ < 1`. -/
theorem gap_pos (hM : IsMarkov H) (hS : ∀ x y, H x y = H y x)
    (hL : ∀ x, 1 / 2 ≤ H x x) {δ : ℝ} (hδ : 0 ≤ δ) {s : ℕ}
    (hcon : M1.Contracts H δ s) : 0 < 1 - lambdaTwo H := by
  obtain ⟨hs, hg⟩ := gap_ge hM hS hL hδ hcon
  have : (0 : ℝ) < 1 / (4 * (s : ℝ)) := by
    have : (0 : ℝ) < s := by exact_mod_cast hs
    positivity
  linarith

/-- Relaxation upper bound `tRel ≤ 4s`. -/
theorem tRel_le (hM : IsMarkov H) (hS : ∀ x y, H x y = H y x)
    (hL : ∀ x, 1 / 2 ≤ H x x) {δ : ℝ} (hδ : 0 ≤ δ) {s : ℕ}
    (hcon : M1.Contracts H δ s) : tRel H ≤ 4 * (s : ℝ) := by
  obtain ⟨hs, hg⟩ := gap_ge hM hS hL hδ hcon
  have hsr : (0 : ℝ) < 4 * (s : ℝ) := by
    have : (0 : ℝ) < s := by exact_mod_cast hs
    positivity
  have hpos := gap_pos hM hS hL hδ hcon
  unfold tRel
  rw [inv_le_comm₀ hpos hsr, ← one_div]
  exact hg

end Lambda

end DG.U3
