import DG.E2
import DG.O1
import DG.D2

noncomputable section
set_option linter.unusedSectionVars false
open scoped BigOperators
open Matrix
namespace DG.R1
open DG

/-! ### Variational upper bound for the gap -/

section General
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem π_eq (x : α) : (π x : ℝ) = (Fintype.card α : ℝ)⁻¹ := rfl

theorem E_eq_inv_mul (f : α → ℝ) : E π f = (Fintype.card α : ℝ)⁻¹ * ∑ x, f x := by
  unfold E; rw [Finset.mul_sum]; rfl

/-- `Dir H f = (f·f - f·Hf)/|α|` for a symmetric Markov kernel. -/
theorem dir_eq {H : Kernel α} (hM : IsMarkov H) (hS : ∀ x y, H x y = H y x) (f : α → ℝ) :
    Dir H f = (Fintype.card α : ℝ)⁻¹ * (f ⬝ᵥ f - f ⬝ᵥ act H f) := by
  have hm : E1.MarkovData H := ⟨fun x => (hM x).1, fun x => (hM x).2⟩
  have h := E1.sum_sq_sub H hm hS f
  unfold Dir
  have hr : (∑ x, ∑ y, π x * H x y * (f x - f y) ^ 2) =
      (Fintype.card α : ℝ)⁻¹ * ∑ x, ∑ y, H x y * (f x - f y) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [π_eq]; ring
  rw [hr, h]
  change _ = _ * (f ⬝ᵥ f - f ⬝ᵥ E1.applyKernel H f)
  ring

theorem var_eq_centred [Nonempty α] (h : α → ℝ) :
    Var π h = E π (fun x => (h x - E π h) ^ 2) := by
  have hs : ∑ x : α, (π x : ℝ) = 1 := D2.sum_π
  set m := E π h with hmdef
  have he : ∀ x, (π x : ℝ) * (h x - m) ^ 2 =
      π x * h x ^ 2 - 2 * m * (π x * h x) + m ^ 2 * π x := fun x => by ring
  unfold Var
  conv_rhs => unfold E
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs]
  change E π (fun x => h x ^ 2) - m ^ 2 = E π (fun x => h x ^ 2) - 2 * m * E π h + m ^ 2 * 1
  rw [← hmdef]; ring

theorem E_centred [Nonempty α] (h : α → ℝ) : E π (fun x => h x - E π h) = 0 := by
  have hs : ∑ x : α, (π x : ℝ) = 1 := D2.sum_π
  have h1 : E π (fun x => h x - E π h) = E π h - E π h * ∑ x : α, (π x : ℝ) := by
    unfold E
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [h1, hs, mul_one, sub_self]

variable [Nontrivial α] {H : Kernel α}

/-- `(1 - λ₂) Var h ≤ Dir h` for every `h`. -/
theorem gap_mul_var_le_dir (hM : IsMarkov H) (hS : ∀ x y, H x y = H y x) (h : α → ℝ) :
    (1 - lambdaTwo H) * Var π h ≤ Dir H h := by
  set f : α → ℝ := fun x => h x - E π h with hf
  have hf0 : E π f = 0 := E_centred h
  have hray := E1.rayleigh hM hS hf0
  have hvar : Var π h = (Fintype.card α : ℝ)⁻¹ * (f ⬝ᵥ f) := by
    rw [var_eq_centred, E_eq_inv_mul]
    congr 1
    simp only [dotProduct, hf, sq]
  have hdir : Dir H h = Dir H f := (O1.dir_sub_const H h (E π h)).symm
  rw [hvar, hdir, dir_eq hM hS f]
  have hc : (0 : ℝ) ≤ (Fintype.card α : ℝ)⁻¹ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hray hc]

/-- Variational bound `1 - λ₂ ≤ Dir h / Var h` when `Var h > 0`. -/
theorem gap_le_dir_div_var (hM : IsMarkov H) (hS : ∀ x y, H x y = H y x) {h : α → ℝ}
    (hv : 0 < Var π h) : 1 - lambdaTwo H ≤ Dir H h / Var π h := by
  rw [le_div_iff₀ hv]
  exact gap_mul_var_le_dir hM hS h

/-- If `0 < a ≤ λ₂` and every start reaches `ε`, then `log (1/(2ε)) ≤ tMix (-log a)`. -/
theorem log_le_tMix_mul (hM : IsMarkov H) (hS : ∀ x y, H x y = H y x)
    (hL : ∀ x, 1 / 2 ≤ H x x) {ε : ℝ} (hhit : HitExists H ε) {a : ℝ} (ha : 0 < a)
    (hal : a ≤ lambdaTwo H) :
    Real.log (1 / (2 * ε)) ≤ (tMix H ε : ℝ) * (-Real.log a) := by
  have hpow := E2.lambdaTwo_pow_tMix_le hM hS hL hhit
  have hlam : 0 < lambdaTwo H := lt_of_lt_of_le ha hal
  have hapow : a ^ tMix H ε ≤ 2 * ε :=
    (pow_le_pow_left₀ ha.le hal _).trans hpow
  have hpos : 0 < a ^ tMix H ε := pow_pos ha _
  have hε : 0 < 2 * ε := lt_of_lt_of_le hpos hapow
  have hlog := Real.log_le_log hpos hapow
  rw [Real.log_pow] at hlog
  rw [one_div, Real.log_inv]
  linarith

theorem neg_log_le {a : ℝ} (hal : 1 / 2 ≤ a) (ha1 : a ≤ 1) : -Real.log a ≤ 2 * (1 - a) := by
  have ha : 0 < a := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
  rw [Real.log_inv] at h
  have : a⁻¹ - 1 ≤ 2 * (1 - a) := by
    rw [inv_eq_one_div, div_sub_one ha.ne', div_le_iff₀ ha]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (by linarith : (0:ℝ) ≤ 2 * a - 1)]
  linarith

end General

/-! ### The positive-cell observable for `K_F` -/

variable {D : ℕ} {B : Margins D}
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable

/-- `1 - λ₂ ≤ q / (1 - π A_e)` for `K_F` with `F ≥ N²`. -/
theorem gap_le_div [Nontrivial (Ω B)] {F : ℝ} (hF : 0 < F) (hN : n B ^ 2 ≤ F)
    (e : Fin B.I × Fin B.J) (hm : positiveCellMass B e.1 e.2 < 1) :
    1 - lambdaTwo (KF B F) ≤ q B F / (1 - positiveCellMass B e.1 e.2) := by
  set m := positiveCellMass B e.1 e.2
  have hm0 : 0 < m := O1.mass_pos e
  have hv : Var π (O1.ind B e) = m * (1 - m) := O1.var_ind e
  have hvpos : 0 < Var π (O1.ind B e) := by rw [hv]; exact mul_pos hm0 (by linarith)
  have hg := gap_le_dir_div_var (B3.KF_markov hF hN) (B3.KF_symm F) hvpos
  have hd := O1.dir_ind_le e hF
  calc 1 - lambdaTwo (KF B F) ≤ Dir (KF B F) (O1.ind B e) / Var π (O1.ind B e) := hg
    _ ≤ m * q B F / (m * (1 - m)) := by
        rw [hv]; exact div_le_div_of_nonneg_right hd (by nlinarith)
    _ = q B F / (1 - m) := by
        rw [mul_div_mul_left _ _ hm0.ne']

theorem q_nonneg {F : ℝ} (hF : 0 < F) : 0 ≤ q B F := by
  unfold q n; positivity

/-- `1 - λ₂ ≤ 2q` when `π A_e ≤ 1/2`. -/
theorem gap_le_two_q [Nontrivial (Ω B)] {F : ℝ} (hF : 0 < F) (hN : n B ^ 2 ≤ F)
    (e : Fin B.I × Fin B.J) (hm : positiveCellMass B e.1 e.2 ≤ 1 / 2) :
    1 - lambdaTwo (KF B F) ≤ 2 * q B F := by
  have h := gap_le_div hF hN e (by linarith)
  have hq := q_nonneg (B := B) hF
  have h1 : 0 < 1 - positiveCellMass B e.1 e.2 := by linarith
  calc 1 - lambdaTwo (KF B F) ≤ q B F / (1 - positiveCellMass B e.1 e.2) := h
    _ ≤ 2 * q B F := by
        rw [div_le_iff₀ h1]; nlinarith

theorem four_le_N (hD : 0 < D) (h4 : 4 * D ^ 2 ≤ B.N) : 4 ≤ B.N := by
  have : 1 ≤ D ^ 2 := Nat.one_le_pow _ _ hD
  omega

theorem n_pos' (hD : 0 < D) (h4 : 4 * D ^ 2 ≤ B.N) : 0 < n B := by
  have := four_le_N hD h4
  unfold n; exact_mod_cast (show 0 < B.N by omega)

theorem two_D_cube_lt (hD : 0 < D) (h3 : 4 * D ^ 3 ≤ B.N) : 2 * D ^ 3 < B.N := by
  have : 1 ≤ D ^ 3 := Nat.one_le_pow _ _ hD
  omega

theorem nontrivial (hD : 0 < D) (h4 : 4 * D ^ 2 ≤ B.N) (h3 : 4 * D ^ 3 ≤ B.N) :
    Nontrivial (Ω B) := O1.nontrivial hD h4 (two_D_cube_lt hD h3)

theorem mass_le_half (hD : 0 < D) (h4 : 4 * D ^ 2 ≤ B.N) (h3 : 4 * D ^ 3 ≤ B.N)
    (e : Fin B.I × Fin B.J) : positiveCellMass B e.1 e.2 ≤ 1 / 2 := by
  have h := O1.mass_le hD h4 e
  have hn := n_pos' hD h4
  have h3r : 4 * (D : ℝ) ^ 3 ≤ n B := by unfold n; exact_mod_cast h3
  calc positiveCellMass B e.1 e.2 ≤ 2 * (D : ℝ) ^ 3 / n B := h
    _ ≤ 1 / 2 := by rw [div_le_iff₀ hn]; linarith

theorem cell_exists (hD : 0 < D) (h4 : 4 * D ^ 2 ≤ B.N) : Nonempty (Fin B.I × Fin B.J) :=
  O1.cells_nonempty (by have := four_le_N hD h4; omega)

/-- Gap upper bound: `1 - λ₂(K_F) ≤ 2q` for `F ≥ N²`, `N ≥ 4D²`, `N ≥ 4D³`. -/
theorem gap_le (hD : 0 < D) (h4 : 4 * D ^ 2 ≤ B.N) (h3 : 4 * D ^ 3 ≤ B.N)
    {F : ℝ} (hF : 0 < F) (hN : n B ^ 2 ≤ F) :
    1 - lambdaTwo (KF B F) ≤ 2 * q B F := by
  haveI := nontrivial hD h4 h3
  obtain ⟨e⟩ := cell_exists hD h4
  exact gap_le_two_q hF hN e (mass_le_half hD h4 h3 e)

theorem L_mul_q {F : ℝ} (hF : 0 < F) (hn : 0 < n B) : L B F * q B F = 1 := by
  unfold L q; field_simp

/-- Relaxation lower bound `tRel ≥ L/2`, given a positive gap. -/
theorem tRel_ge (hD : 0 < D) (h4 : 4 * D ^ 2 ≤ B.N) (h3 : 4 * D ^ 3 ≤ B.N)
    {F : ℝ} (hF : 0 < F) (hN : n B ^ 2 ≤ F) (hgap : 0 < 1 - lambdaTwo (KF B F)) :
    L B F / 2 ≤ tRel (KF B F) := by
  have hg := gap_le hD h4 h3 hF hN
  have hn := n_pos' hD h4
  have hLq := L_mul_q hF hn
  have hq : 0 < q B F := by unfold q; positivity
  unfold tRel
  have h1 : (2 * q B F)⁻¹ ≤ (1 - lambdaTwo (KF B F))⁻¹ := inv_anti₀ hgap hg
  have h2 : L B F / 2 = (2 * q B F)⁻¹ := by
    field_simp; linarith
  rw [h2]; exact h1

/-- `λ₂(K_F) ≥ 1 - 2q ≥ 1/2` when `q ≤ 1/4`. -/
theorem lambdaTwo_ge (hD : 0 < D) (h4 : 4 * D ^ 2 ≤ B.N) (h3 : 4 * D ^ 3 ≤ B.N)
    {F : ℝ} (hF : 0 < F) (hN : n B ^ 2 ≤ F) :
    1 - 2 * q B F ≤ lambdaTwo (KF B F) := by
  have := gap_le hD h4 h3 hF hN; linarith

/-- High-accuracy lower bound: if every start reaches `ε`, then `tMix ≥ L log(1/(2ε))/4`. -/
theorem tMix_ge (hD : 0 < D) (h4 : 4 * D ^ 2 ≤ B.N) (h3 : 4 * D ^ 3 ≤ B.N)
    {F : ℝ} (hF : 0 < F) (hN : n B ^ 2 ≤ F) (hq : q B F ≤ 1 / 4) {ε : ℝ}
    (hhit : HitExists (KF B F) ε) :
    L B F * Real.log (1 / (2 * ε)) / 4 ≤ (tMix (KF B F) ε : ℝ) := by
  haveI := nontrivial hD h4 h3
  have hM := B3.KF_markov (B := B) hF hN
  have hS := B3.KF_symm (B := B) F
  have hL : ∀ x, 1 / 2 ≤ KF B F x x := fun x => B3.KF_lazy x hF hN
  have hlam := lambdaTwo_ge hD h4 h3 hF hN
  have hq0 := q_nonneg (B := B) hF
  have ha : 0 < 1 - 2 * q B F := by linarith
  have hlog := log_le_tMix_mul hM hS hL hhit ha hlam
  have hneg := neg_log_le (a := 1 - 2 * q B F) (by linarith) (by linarith)
  have hn := n_pos' hD h4
  have hLq := L_mul_q hF hn
  have hL0 : 0 < L B F := by unfold L; positivity
  have ht : (0 : ℝ) ≤ tMix (KF B F) ε := Nat.cast_nonneg _
  have h1 : Real.log (1 / (2 * ε)) ≤ (tMix (KF B F) ε : ℝ) * (4 * q B F) :=
    hlog.trans (mul_le_mul_of_nonneg_left (by linarith) ht)
  have h2 : L B F * Real.log (1 / (2 * ε)) ≤ L B F * ((tMix (KF B F) ε : ℝ) * (4 * q B F)) :=
    mul_le_mul_of_nonneg_left h1 hL0.le
  have h3' : L B F * ((tMix (KF B F) ε : ℝ) * (4 * q B F)) = 4 * (tMix (KF B F) ε : ℝ) := by
    calc L B F * ((tMix (KF B F) ε : ℝ) * (4 * q B F))
        = 4 * (tMix (KF B F) ε : ℝ) * (L B F * q B F) := by ring
      _ = 4 * (tMix (KF B F) ε : ℝ) := by rw [hLq, mul_one]
  linarith

/-- Sharper form: `log(1/(2ε)) ≤ tMix · (-log(1 - q/(1 - π A_e)))`. -/
theorem log_le_tMix_mul_cell [Nontrivial (Ω B)] {F : ℝ} (hF : 0 < F) (hN : n B ^ 2 ≤ F)
    (e : Fin B.I × Fin B.J) (hm : positiveCellMass B e.1 e.2 < 1)
    (ha : 0 < 1 - q B F / (1 - positiveCellMass B e.1 e.2)) {ε : ℝ}
    (hhit : HitExists (KF B F) ε) :
    Real.log (1 / (2 * ε)) ≤
      (tMix (KF B F) ε : ℝ) * (-Real.log (1 - q B F / (1 - positiveCellMass B e.1 e.2))) := by
  have hg := gap_le_div hF hN e hm
  exact log_le_tMix_mul (B3.KF_markov hF hN) (B3.KF_symm F) (fun x => B3.KF_lazy x hF hN)
    hhit ha (by linarith)

end DG.R1
