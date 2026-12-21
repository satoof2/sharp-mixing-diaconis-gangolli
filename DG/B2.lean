import DG.Core
import Mathlib.Tactic

noncomputable section
open scoped BigOperators

namespace DG.B2
open DG

variable {D : ℕ} {B : Margins D}

/-- Positive cells of a table. -/
def posCells (x : Ω B) : Finset (Fin B.I × Fin B.J) :=
  Finset.univ.filter fun e => 0 < cell x e.1 e.2

theorem mem_posCells {x : Ω B} {e : Fin B.I × Fin B.J} :
    e ∈ posCells x ↔ 0 < cell x e.1 e.2 := by
  simp [posCells]

theorem cell_sum (x : Ω B) : ∑ e : Fin B.I × Fin B.J, cell x e.1 e.2 = B.N := by
  rw [Fintype.sum_prod_type, ← B.r_sum]
  exact Finset.sum_congr rfl fun i _ => x.property.1 i

theorem posCells_sum (x : Ω B) : ∑ e ∈ posCells x, cell x e.1 e.2 = B.N := by
  rw [← cell_sum x, posCells, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs with h
  · rfl
  · omega

theorem posCells_card_le (x : Ω B) : (posCells x).card ≤ B.N := by
  rw [← posCells_sum x, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun e he => (mem_posCells.mp he)

theorem N_le_D_mul_posCells_card (x : Ω B) : B.N ≤ D * (posCells x).card := by
  rw [← posCells_sum x, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun e _ => cell_le x e.1 e.2

theorem I_le_N (B : Margins D) : B.I ≤ B.N := by
  rw [← B.r_sum]
  calc B.I = ∑ _i : Fin B.I, 1 := by simp
    _ ≤ ∑ i, B.r i := Finset.sum_le_sum fun i _ => B.r_pos i

theorem J_le_N (B : Margins D) : B.J ≤ B.N := by
  rw [← B.c_sum]
  calc B.J = ∑ _j : Fin B.J, 1 := by simp
    _ ≤ ∑ j, B.c j := Finset.sum_le_sum fun j _ => B.c_pos j

theorem N_le_D_mul_I (B : Margins D) : B.N ≤ D * B.I := by
  rw [← B.r_sum]
  calc ∑ i, B.r i ≤ ∑ _i : Fin B.I, D := Finset.sum_le_sum fun i _ => B.r_le i
    _ = D * B.I := by simp [mul_comm]

theorem N_le_D_mul_J (B : Margins D) : B.N ≤ D * B.J := by
  rw [← B.c_sum]
  calc ∑ j, B.c j ≤ ∑ _j : Fin B.J, D := Finset.sum_le_sum fun j _ => B.c_le j
    _ = D * B.J := by simp [mul_comm]

theorem two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    cases k with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring

theorem four_R (B : Margins D) : 4 * R B = B.I * (B.I - 1) * (B.J * (B.J - 1)) := by
  rw [R, ← two_mul_choose_two, ← two_mul_choose_two]; ring

private theorem sq_le_two_mul_pred {m : ℕ} (h : 2 ≤ m) : m ^ 2 ≤ 2 * (m * (m - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  simp only [show k + 2 - 1 = k + 1 by omega]; nlinarith

private theorem mul_pred_le_sq (m : ℕ) : m * (m - 1) ≤ m ^ 2 := by
  rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem two_le_I (hD : 0 < D) (h : 2 * D ≤ B.N) : 2 ≤ B.I := by
  have := N_le_D_mul_I B
  by_contra hc
  have : D * B.I ≤ D * 1 := Nat.mul_le_mul_left _ (by omega)
  nlinarith

theorem two_le_J (hD : 0 < D) (h : 2 * D ≤ B.N) : 2 ≤ B.J := by
  have := N_le_D_mul_J B
  by_contra hc
  have : D * B.J ≤ D * 1 := Nat.mul_le_mul_left _ (by omega)
  nlinarith

theorem four_R_le (B : Margins D) : 4 * R B ≤ B.N ^ 4 := by
  rw [four_R]
  have h1 := (mul_pred_le_sq B.I).trans (Nat.pow_le_pow_left (I_le_N B) 2)
  have h2 := (mul_pred_le_sq B.J).trans (Nat.pow_le_pow_left (J_le_N B) 2)
  calc _ ≤ B.N ^ 2 * B.N ^ 2 := Nat.mul_le_mul h1 h2
    _ = B.N ^ 4 := by ring

private theorem N_sq_le {m : ℕ} (hm : 2 ≤ m) (hN : B.N ≤ D * m) :
    B.N ^ 2 ≤ 2 * D ^ 2 * (m * (m - 1)) := by
  have h1 := sq_le_two_mul_pred hm
  calc B.N ^ 2 ≤ (D * m) ^ 2 := Nat.pow_le_pow_left hN 2
    _ = D ^ 2 * m ^ 2 := by ring
    _ ≤ D ^ 2 * (2 * (m * (m - 1))) := Nat.mul_le_mul_left _ h1
    _ = 2 * D ^ 2 * (m * (m - 1)) := by ring

theorem N_pow_four_le (hD : 0 < D) (h : 2 * D ≤ B.N) :
    B.N ^ 4 ≤ 4 * D ^ 4 * (4 * R B) := by
  rw [four_R]
  have hI := N_sq_le (two_le_I hD h) (N_le_D_mul_I B)
  have hJ := N_sq_le (two_le_J hD h) (N_le_D_mul_J B)
  calc B.N ^ 4 = B.N ^ 2 * B.N ^ 2 := by ring
    _ ≤ (2 * D ^ 2 * (B.I * (B.I - 1))) * (2 * D ^ 2 * (B.J * (B.J - 1))) :=
        Nat.mul_le_mul hI hJ
    _ = _ := by ring

theorem two_D_le_of (hD : 0 < D) (h : 2 * D ^ 2 ≤ B.N) : 2 * D ≤ B.N := by
  have : D ≤ D ^ 2 := by nlinarith
  omega

theorem two_le_N (hD : 0 < D) (h : 2 * D ^ 2 ≤ B.N) : 2 ≤ B.N := by
  have : 1 ≤ D ^ 2 := Nat.one_le_pow _ _ hD
  omega

theorem N_pos (hD : 0 < D) (h : 2 * D ^ 2 ≤ B.N) : 0 < B.N := by
  have := two_le_N hD h; omega

private theorem N_le_mul_pred (hD : 0 < D) (h : 2 * D ^ 2 ≤ B.N) {m : ℕ} (hm : 2 ≤ m)
    (hN : B.N ≤ D * m) : B.N ≤ m * (m - 1) := by
  have h1 := N_sq_le hm hN
  have hD2 : 0 < 2 * D ^ 2 := by positivity
  have : 2 * D ^ 2 * B.N ≤ 2 * D ^ 2 * (m * (m - 1)) := by
    calc 2 * D ^ 2 * B.N ≤ B.N * B.N := Nat.mul_le_mul_right _ h
      _ = B.N ^ 2 := by ring
      _ ≤ _ := h1
  exact Nat.le_of_mul_le_mul_left this hD2

theorem N_sq_le_four_R (hD : 0 < D) (h : 2 * D ^ 2 ≤ B.N) : B.N ^ 2 ≤ 4 * R B := by
  have h2 := two_D_le_of hD h
  rw [four_R, sq]
  exact Nat.mul_le_mul (N_le_mul_pred hD h (two_le_I hD h2) (N_le_D_mul_I B))
    (N_le_mul_pred hD h (two_le_J hD h2) (N_le_D_mul_J B))

/-! Real-valued forms. -/

theorem n_eq (B : Margins D) : n B = (B.N : ℝ) := rfl

theorem n_pos (hD : 0 < D) (h : 2 * D ^ 2 ≤ B.N) : 0 < n B := by
  rw [n]; exact_mod_cast N_pos hD h

theorem two_le_n (hD : 0 < D) (h : 2 * D ^ 2 ≤ B.N) : 2 ≤ n B := by
  rw [n]; exact_mod_cast two_le_N hD h

theorem n_sq_le_four_R (hD : 0 < D) (h : 2 * D ^ 2 ≤ B.N) :
    n B ^ 2 ≤ 4 * (R B : ℝ) := by
  rw [n]; exact_mod_cast N_sq_le_four_R hD h

theorem four_R_le_n_pow (B : Margins D) : 4 * (R B : ℝ) ≤ n B ^ 4 := by
  rw [n]; exact_mod_cast four_R_le B

theorem n_pow_four_le (hD : 0 < D) (h : 2 * D ≤ B.N) :
    n B ^ 4 ≤ 4 * (D : ℝ) ^ 4 * (4 * (R B : ℝ)) := by
  rw [n]; exact_mod_cast N_pow_four_le hD h

theorem four_R_pos (hD : 0 < D) (h : 2 * D ^ 2 ≤ B.N) : 0 < 4 * (R B : ℝ) :=
  lt_of_lt_of_le (by have := n_pos hD h; positivity) (n_sq_le_four_R hD h)

theorem scale_eq (B : Margins D) : scale B = 4 * (R B : ℝ) / n B := rfl

theorem L_four_R (B : Margins D) : L B (4 * (R B : ℝ)) = scale B := rfl

theorem n_le_scale (hD : 0 < D) (h : 2 * D ^ 2 ≤ B.N) : n B ≤ scale B := by
  have hn := n_pos hD h
  rw [scale, le_div_iff₀ hn, ← sq]
  exact n_sq_le_four_R hD h

theorem one_le_scale (hD : 0 < D) (h : 2 * D ^ 2 ≤ B.N) : 1 ≤ scale B :=
  le_trans (by linarith [two_le_n hD h]) (n_le_scale hD h)

theorem scale_pos (hD : 0 < D) (h : 2 * D ^ 2 ≤ B.N) : 0 < scale B :=
  lt_of_lt_of_le one_pos (one_le_scale hD h)

theorem scale_le (hD : 0 < D) (h : 2 * D ^ 2 ≤ B.N) : scale B ≤ n B ^ 3 := by
  have hn := n_pos hD h
  rw [scale, div_le_iff₀ hn]
  calc 4 * (R B : ℝ) ≤ n B ^ 4 := four_R_le_n_pow B
    _ = n B ^ 3 * n B := by ring

theorem scale_ge (hD : 0 < D) (h : 2 * D ^ 2 ≤ B.N) :
    n B ^ 3 / (4 * (D : ℝ) ^ 4) ≤ scale B := by
  have hn := n_pos hD h
  have hDr : (0 : ℝ) < 4 * (D : ℝ) ^ 4 := by
    have : (0 : ℝ) < D := by exact_mod_cast hD
    positivity
  rw [div_le_iff₀ hDr, scale, div_mul_eq_mul_div, le_div_iff₀ hn]
  calc n B ^ 3 * n B = n B ^ 4 := by ring
    _ ≤ 4 * (D : ℝ) ^ 4 * (4 * (R B : ℝ)) := n_pow_four_le hD (two_D_le_of hD h)
    _ = _ := by ring

theorem p_four_R_le_one (hD : 0 < D) (h : 2 * D ^ 2 ≤ B.N) :
    p B (4 * (R B : ℝ)) ≤ 1 := by
  rw [p, div_le_one (four_R_pos hD h)]
  exact n_sq_le_four_R hD h

end DG.B2
