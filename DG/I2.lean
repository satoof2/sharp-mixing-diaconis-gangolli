import DG.C2
import DG.G1
import DG.G2
import DG.I1

noncomputable section
open scoped BigOperators
namespace DG.I2
open DG
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable
variable {D : ℕ} {B : Margins D}

/-! ### `W ≤ D^T` and the upper bound for `Z` -/

theorem factorial_le_pow {j : ℕ} (h : j ≤ D) : j.factorial ≤ D ^ (j - 1) := by
  induction j with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have h' := ih (by omega)
      rw [Nat.factorial_succ, show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
      calc (k + 1) * k.factorial ≤ D * D ^ (k - 1) := Nat.mul_le_mul h h'
        _ = D ^ (k - 1) * D := by ring

theorem W_nat_le (x : Ω B) : ∏ i, ∏ j, (cell x i j).factorial ≤ D ^ T x := by
  calc ∏ i, ∏ j, (cell x i j).factorial ≤ ∏ i, ∏ j, D ^ (cell x i j - 1) :=
        Finset.prod_le_prod' fun i _ => Finset.prod_le_prod' fun j _ =>
          factorial_le_pow (cell_le x i j)
    _ = D ^ T x := by
        rw [G1.T_eq_sum, Fintype.sum_prod_type]
        simp only [Finset.prod_pow_eq_pow_sum]

theorem W_le_pow_T (x : Ω B) : W x ≤ (D : ℝ) ^ T x := by
  have h := W_nat_le x
  unfold W
  exact_mod_cast h

theorem π_nonneg (x : Ω B) : 0 ≤ (π : Ω B → ℝ) x := by
  unfold π
  positivity

theorem E_π_mono {f g : Ω B → ℝ} (h : ∀ x, f x ≤ g x) :
    E (π : Ω B → ℝ) f ≤ E π g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (π_nonneg x)

theorem Z_le_E_pow_T (B : Margins D) :
    Z B ≤ E (π : Ω B → ℝ) (fun x => (D : ℝ) ^ T x) :=
  (C2.Z_le_expectation_weight B).trans (E_π_mono W_le_pow_T)

/-- The `π`-moment of `z^T` is the generating function of the level masses. -/
theorem E_pow_T_eq_levels (z : ℝ) :
    E (π : Ω B → ℝ) (fun x => z ^ T x) =
      ∑ j ∈ Finset.range (B.N + 1), G1.levelMass B j * z ^ j := by
  unfold E
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (B.N + 1))
    (g := fun x : Ω B => T x)
    (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (G1.T_le_N x)))]
  apply Finset.sum_congr rfl
  intro j _
  rw [G1.levelMass_eq, Finset.sum_mul]
  apply Finset.sum_congr
  · ext x
    simp [G1.level]
  · intro x hx
    have hT : T x = j := (Finset.mem_filter.mp hx).2
    simp only [hT]

/-- Tail bound of Lemma `tail`: `Eπ z^T ≤ 2 z^b` whenever `b > 16 D⁴ (z + z²)`. -/
theorem E_pow_T_le (z : ℝ) (b : ℕ) (hz : 1 ≤ z) (hD : 0 < D) (hN : 4 * D ^ 3 ≤ B.N)
    (hb : 2 * (8 * (D : ℝ) ^ 4) * (z + z ^ 2) < b) :
    E (π : Ω B → ℝ) (fun x => z ^ T x) ≤ 2 * z ^ b := by
  letI : Nonempty (Ω B) := omega_nonempty B
  rw [E_pow_T_eq_levels]
  apply G2.moment_le_of_rec (G1.levelMass B) (8 * (D : ℝ) ^ 4) z (B.N + 1) b
    G1.levelMass_nonneg (by positivity) hz (G1.levelMass_rec_one hD hN) _ _
    G1.levelMass_sum hb
  · intro j hj
    have h := G1.levelMass_rec (B := B) j (by omega) hD hN
    rwa [if_neg (by omega)] at h
  · intro j hj
    exact G1.levelMass_eq_zero (by omega)

/-- `1 ≤ Z ≤ 2 D^b` with `b` depending only on `D`. -/
theorem Z_le_const (b : ℕ) (hD : 0 < D) (hN : 4 * D ^ 3 ≤ B.N)
    (hb : 2 * (8 * (D : ℝ) ^ 4) * ((D : ℝ) + (D : ℝ) ^ 2) < b) :
    Z B ≤ 2 * (D : ℝ) ^ b :=
  (Z_le_E_pow_T B).trans
    (E_pow_T_le (D : ℝ) b (by exact_mod_cast hD) hD hN hb)

theorem Z_bounds_const (b : ℕ) (hD : 0 < D) (hN : 4 * D ^ 3 ≤ B.N)
    (hb : 2 * (8 * (D : ℝ) ^ 4) * ((D : ℝ) + (D : ℝ) ^ 2) < b) :
    1 ≤ Z B ∧ Z B ≤ E (π : Ω B → ℝ) W ∧ Z B ≤ 2 * (D : ℝ) ^ b :=
  ⟨Z_one_le B, C2.Z_le_expectation_weight B, Z_le_const b hD hN hb⟩

/-! ### Support of `S` and the ratio along one transition -/

/-- Expectation under `S σ` for `N ≠ 0`: the holding half plus the ordered slot pairs. -/
theorem S_sum_eq (hN : B.N ≠ 0) (σ : Matching B) (g : Matching B → ℝ) :
    ∑ τ, S B σ τ * g τ = g σ / 2 +
      (∑ a : RowSlot B, ∑ b : RowSlot B, g (swapMatching σ a b)) / (2 * (B.N : ℝ) ^ 2) := by
  simp only [S, hN, if_false, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 1
  · ring
  · simp_rw [div_mul_eq_mul_div, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    simp

theorem S_support {σ τ : Matching B} (h : S B σ τ ≠ 0) :
    σ = τ ∨ ∃ a b, swapMatching σ a b = τ := by
  by_cases he : σ = τ
  · exact Or.inl he
  right
  by_contra hno
  push_neg at hno
  apply h
  simp [S, he, hno]

theorem factorial_step_le {m k : ℕ} (hk : k ≤ m + 1) (hD : k ≤ D) (hlt : m < k) :
    k.factorial ≤ m.factorial * D := by
  obtain rfl : k = m + 1 := by omega
  rw [Nat.factorial_succ, mul_comm]
  exact Nat.mul_le_mul_left _ hD

theorem prod_ite_pair (s : Finset (Fin B.I × Fin B.J)) (c : ℕ) :
    ∏ i, ∏ j, (if (i, j) ∈ s then c else 1) = c ^ s.card := by
  have h := Fintype.prod_prod_type (fun e : Fin B.I × Fin B.J => if e ∈ s then c else 1)
  simp only at h
  rw [← h, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- Along an adjacent pair, two cells grow by one and each new value is at most `D`. -/
theorem W_adj_le {x y : Ω B} (h : Adj x y) : W y ≤ (D : ℝ) ^ 2 * W x := by
  have hnat : ∏ i, ∏ j, (cell y i j).factorial ≤
      D ^ 2 * ∏ i, ∏ j, (cell x i j).factorial := by
    obtain ⟨a, s, _, hc⟩ := id h
    calc ∏ i, ∏ j, (cell y i j).factorial
        ≤ ∏ i, ∏ j, ((cell x i j).factorial *
            (if (i, j) ∈ B3.decreasing y x then D else 1)) := by
          apply Finset.prod_le_prod'
          intro i _
          apply Finset.prod_le_prod'
          intro j _
          have hd := G1.delta_bounds a s (i, j)
          have hcij := hc i j
          simp only at hd
          by_cases hlt : cell x i j < cell y i j
          · rw [if_pos (by simp [B3.decreasing, hlt])]
            exact factorial_step_le (by omega) (cell_le y i j) hlt
          · rw [if_neg (by simp [B3.decreasing, hlt]), mul_one]
            exact Nat.factorial_le (by omega)
      _ = (∏ i, ∏ j, (cell x i j).factorial) * D ^ (B3.decreasing y x).card := by
          simp only [Finset.prod_mul_distrib, prod_ite_pair]
      _ = _ := by rw [B3.card_decreasing (B1.adj_symm h)]; ring
  unfold W
  exact_mod_cast hnat

theorem one_le_D_sq (hD : 1 ≤ D) : (1 : ℝ) ≤ (D : ℝ) ^ 2 :=
  one_le_pow₀ (by exact_mod_cast hD)

theorem W_swap_le (hD : 1 ≤ D) (σ : Matching B) (a b : RowSlot B) :
    W (X (swapMatching σ a b)) ≤ (D : ℝ) ^ 2 * W (X σ) := by
  rcases I1.swap_eq_or_adj σ a b with h | h
  · rw [h]
    have := W_pos (X σ)
    nlinarith [one_le_D_sq hD]
  · exact W_adj_le h

theorem W_support_le (hD : 1 ≤ D) {σ τ : Matching B} (h : S B σ τ ≠ 0) :
    W (X τ) ≤ (D : ℝ) ^ 2 * W (X σ) := by
  rcases S_support h with rfl | ⟨a, b, rfl⟩
  · have := W_pos (X σ)
    nlinarith [one_le_D_sq hD]
  · exact W_swap_le hD σ a b

/-- `w(τ) = W(τ)/W(σ)`. -/
def ratio (σ τ : Matching B) : ℝ := W (X τ) / W (X σ)

theorem ratio_pos (σ τ : Matching B) : 0 < ratio σ τ :=
  div_pos (W_pos _) (W_pos _)

theorem ratio_le (hD : 1 ≤ D) {σ τ : Matching B} (h : S B σ τ ≠ 0) :
    ratio σ τ ≤ (D : ℝ) ^ 2 := by
  rw [ratio, div_le_iff₀ (W_pos _)]
  exact W_support_le hD h

theorem inv_le_ratio (hD : 1 ≤ D) {σ τ : Matching B} (h : S B σ τ ≠ 0) :
    ((D : ℝ) ^ 2)⁻¹ ≤ ratio σ τ := by
  have h' : S B τ σ ≠ 0 := by rwa [S_symm]
  have hle := W_support_le hD h'
  have hD2 : (0 : ℝ) < (D : ℝ) ^ 2 := lt_of_lt_of_le zero_lt_one (one_le_D_sq hD)
  rw [ratio, le_div_iff₀ (W_pos _)]
  calc ((D : ℝ) ^ 2)⁻¹ * W (X σ) ≤ ((D : ℝ) ^ 2)⁻¹ * ((D : ℝ) ^ 2 * W (X τ)) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hD2.le)
    _ = W (X τ) := by field_simp

theorem T_support_le {σ τ : Matching B} (h : S B σ τ ≠ 0) :
    T (X τ) ≤ T (X σ) + 2 := by
  rcases S_support h with rfl | ⟨a, b, rfl⟩
  · omega
  · rcases I1.swap_eq_or_adj σ a b with h | h
    · rw [h]; omega
    · exact G1.T_le_T_add_two h

/-! ### Logarithm of ratios in `[c⁻¹, c]` -/

theorem abs_log_le {w c : ℝ} (hc : 1 ≤ c) (hw : c⁻¹ ≤ w) :
    |Real.log w| ≤ c * |w - 1| := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hw0 : 0 < w := lt_of_lt_of_le (inv_pos.mpr hc0) hw
  rcases le_total 1 w with h1 | h1
  · have hl := Real.log_nonneg h1
    have hs := Real.log_le_sub_one_of_pos hw0
    rw [abs_of_nonneg hl, abs_of_nonneg (by linarith)]
    nlinarith
  · have hl := Real.log_nonpos hw0.le h1
    have hs := Real.log_le_sub_one_of_pos (inv_pos.mpr hw0)
    rw [Real.log_inv] at hs
    have hinv : w⁻¹ ≤ c := by rw [inv_le_comm₀ hw0 hc0]; exact hw
    have hw1 : w⁻¹ - 1 = w⁻¹ * (1 - w) := by field_simp
    rw [abs_of_nonpos hl, abs_of_nonpos (by linarith)]
    have : w⁻¹ * (1 - w) ≤ c * (1 - w) := mul_le_mul_of_nonneg_right hinv (by linarith)
    linarith

section Average
variable {α : Type*} [Fintype α]

theorem E_bounds {v w : α → ℝ} (hv : Prob v) {lo hi : ℝ}
    (h : ∀ x, v x ≠ 0 → lo ≤ w x ∧ w x ≤ hi) : lo ≤ E v w ∧ E v w ≤ hi := by
  have hlo : ∀ x, v x * lo ≤ v x * w x := by
    intro x
    by_cases hx : v x = 0
    · simp [hx]
    · exact mul_le_mul_of_nonneg_left (h x hx).1 (hv.1 x)
  have hhi : ∀ x, v x * w x ≤ v x * hi := by
    intro x
    by_cases hx : v x = 0
    · simp [hx]
    · exact mul_le_mul_of_nonneg_left (h x hx).2 (hv.1 x)
  constructor
  · calc lo = ∑ x, v x * lo := by rw [← Finset.sum_mul, hv.2, one_mul]
      _ ≤ E v w := Finset.sum_le_sum fun x _ => hlo x
  · calc E v w ≤ ∑ x, v x * hi := Finset.sum_le_sum fun x _ => hhi x
      _ = hi := by rw [← Finset.sum_mul, hv.2, one_mul]

theorem abs_E_sub_one_le {v w : α → ℝ} (hv : Prob v) :
    |E v w - 1| ≤ E v (fun x => |w x - 1|) := by
  have he : E v w - 1 = ∑ x, v x * (w x - 1) := by
    simp only [E, mul_sub, mul_one, Finset.sum_sub_distrib, hv.2]
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro x _
  rw [abs_mul, abs_of_nonneg (hv.1 x)]

/-- `d = E_v w` stays in `[c⁻¹, c]` and `|log d| ≤ c E_v |w - 1|`. -/
theorem abs_log_E_le {v w : α → ℝ} (hv : Prob v) {c : ℝ} (hc : 1 ≤ c)
    (h : ∀ x, v x ≠ 0 → c⁻¹ ≤ w x ∧ w x ≤ c) :
    |Real.log (E v w)| ≤ c * E v (fun x => |w x - 1|) := by
  have hb := E_bounds hv h
  have hc0 : 0 ≤ c := le_trans zero_le_one hc
  exact (abs_log_le hc hb.1).trans (mul_le_mul_of_nonneg_left (abs_E_sub_one_le hv) hc0)

end Average

/-! ### Probability that one transition changes the weight -/

/-- A swap of two slots in cells of value one, with both crossing cells empty,
does not change `W`. -/
theorem W_swap_eq (σ : Matching B) (a b : RowSlot B)
    (ha : cell (X σ) a.1 (σ a).1 ≤ 1) (hb : cell (X σ) b.1 (σ b).1 ≤ 1)
    (hab : cell (X σ) a.1 (σ b).1 = 0) (hba : cell (X σ) b.1 (σ a).1 = 0) :
    W (X (swapMatching σ a b)) = W (X σ) := by
  by_cases hi : a.1 = b.1
  · rw [I1.X_swap_eq_of_same_row σ a b hi]
  by_cases hj : (σ a).1 = (σ b).1
  · rw [I1.X_swap_eq_of_same_col σ a b hj]
  have key : ∀ i j, cell (X (swapMatching σ a b)) i j = cell (X σ) i j ∨
      (cell (X (swapMatching σ a b)) i j ≤ 1 ∧ cell (X σ) i j ≤ 1) := by
    intro i j
    have hd := I1.swap_cell_difference σ a b i j
    by_cases h1 : a.1 = i ∧ (σ b).1 = j
    · have h2 : ¬ (b.1 = i ∧ (σ a).1 = j) := fun h => hi (h1.1.trans h.1.symm)
      have h3 : ¬ (a.1 = i ∧ (σ a).1 = j) := fun h => hj (h.2.trans h1.2.symm)
      have h4 : ¬ (b.1 = i ∧ (σ b).1 = j) := fun h => hi (h1.1.trans h.1.symm)
      have h0 : cell (X σ) i j = 0 := by rw [← h1.1, ← h1.2]; exact hab
      rw [if_pos h1, if_neg h2, if_neg h3, if_neg h4] at hd
      right; constructor <;> omega
    by_cases h2 : b.1 = i ∧ (σ a).1 = j
    · have h3 : ¬ (a.1 = i ∧ (σ a).1 = j) := fun h => hi (h.1.trans h2.1.symm)
      have h4 : ¬ (b.1 = i ∧ (σ b).1 = j) := fun h => hj (h2.2.trans h.2.symm)
      have h0 : cell (X σ) i j = 0 := by rw [← h2.1, ← h2.2]; exact hba
      rw [if_neg h1, if_pos h2, if_neg h3, if_neg h4] at hd
      right; constructor <;> omega
    by_cases h3 : a.1 = i ∧ (σ a).1 = j
    · have h4 : ¬ (b.1 = i ∧ (σ b).1 = j) := fun h => hi (h3.1.trans h.1.symm)
      have h0 : cell (X σ) i j ≤ 1 := by rw [← h3.1, ← h3.2]; exact ha
      rw [if_neg h1, if_neg h2, if_pos h3, if_neg h4] at hd
      right; constructor <;> omega
    by_cases h4 : b.1 = i ∧ (σ b).1 = j
    · have h0 : cell (X σ) i j ≤ 1 := by rw [← h4.1, ← h4.2]; exact hb
      rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4] at hd
      right; constructor <;> omega
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4] at hd
    left; omega
  have hnat : ∏ i, ∏ j, (cell (X (swapMatching σ a b)) i j).factorial =
      ∏ i, ∏ j, (cell (X σ) i j).factorial := by
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    rcases key i j with h | ⟨h1, h2⟩
    · rw [h]
    · rw [Nat.factorial_eq_one.mpr h1, Nat.factorial_eq_one.mpr h2]
  unfold W
  exact_mod_cast hnat

/-- Pointwise: a weight change needs a repeated cell at an endpoint or a nonempty
crossing cell. -/
theorem changed_indicator_le (σ : Matching B) (a b : RowSlot B) :
    (if W (X (swapMatching σ a b)) ≠ W (X σ) then (1 : ℝ) else 0) ≤
      (if 2 ≤ cell (X σ) a.1 (σ a).1 then 1 else 0) +
      (if 2 ≤ cell (X σ) b.1 (σ b).1 then 1 else 0) +
      (if 0 < cell (X σ) a.1 (σ b).1 then 1 else 0) +
      (if 0 < cell (X σ) b.1 (σ a).1 then 1 else 0) := by
  by_cases hc : W (X (swapMatching σ a b)) ≠ W (X σ)
  · rw [if_pos hc]
    by_cases h1 : 2 ≤ cell (X σ) a.1 (σ a).1
    · rw [if_pos h1]; split_ifs <;> norm_num
    by_cases h2 : 2 ≤ cell (X σ) b.1 (σ b).1
    · rw [if_pos h2]; split_ifs <;> norm_num
    by_cases h3 : 0 < cell (X σ) a.1 (σ b).1
    · rw [if_pos h3]; split_ifs <;> norm_num
    by_cases h4 : 0 < cell (X σ) b.1 (σ a).1
    · rw [if_pos h4, if_neg h1, if_neg h2, if_neg h3]; norm_num
    exact absurd (W_swap_eq σ a b (by omega) (by omega) (by omega) (by omega)) hc
  · rw [if_neg hc]
    split_ifs <;> norm_num

/-- Sum over row slots of a function of the slot's cell. -/
theorem sum_rowSlot_loc (σ : Matching B) (h : Fin B.I × Fin B.J → ℝ) :
    ∑ a : RowSlot B, h (a.1, (σ a).1) =
      ∑ e : Fin B.I × Fin B.J, (cell (X σ) e.1 e.2 : ℝ) * h e := by
  change ∑ a, h (I1.loc σ a) = _
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := I1.loc σ)
    (f := fun a => h (I1.loc σ a))]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_congr rfl (g := fun _ => h e), Finset.sum_const, nsmul_eq_mul]
  · congr 1
    rw [← I1.card_cellSlots σ e.1 e.2]
    norm_cast
  · intro a ha
    rw [(Finset.mem_filter.mp ha).2]

theorem sum_repeated_le (σ : Matching B) :
    ∑ a : RowSlot B, (if 2 ≤ cell (X σ) a.1 (σ a).1 then (1 : ℝ) else 0) ≤
      2 * (T (X σ) : ℝ) := by
  rw [show (∑ a : RowSlot B, (if 2 ≤ cell (X σ) a.1 (σ a).1 then (1 : ℝ) else 0)) =
      ∑ e : Fin B.I × Fin B.J, (cell (X σ) e.1 e.2 : ℝ) *
        (if 2 ≤ cell (X σ) e.1 e.2 then (1 : ℝ) else 0) from
      sum_rowSlot_loc σ (fun e => if 2 ≤ cell (X σ) e.1 e.2 then (1 : ℝ) else 0)]
  rw [G1.T_eq_sum, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  split_ifs with h
  · rw [Nat.cast_sub (by omega), mul_one]
    have : (2 : ℝ) ≤ cell (X σ) e.1 e.2 := by exact_mod_cast h
    push_cast
    linarith
  · rw [mul_zero]
    positivity

theorem sum_cross_col_le (σ : Matching B) (i : Fin B.I) :
    ∑ b : RowSlot B, (if 0 < cell (X σ) i (σ b).1 then (1 : ℝ) else 0) ≤ (D : ℝ) ^ 2 := by
  rw [Equiv.sum_comp σ (fun c : ColSlot B => if 0 < cell (X σ) i c.1 then (1 : ℝ) else 0)]
  rw [Fintype.sum_sigma]
  calc _ = ∑ j, (B.c j : ℝ) * (if 0 < cell (X σ) i j then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp only
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ j, (D : ℝ) * (cell (X σ) i j : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        have hc : (B.c j : ℝ) ≤ D := by exact_mod_cast B.c_le j
        split_ifs with h
        · have : (1 : ℝ) ≤ cell (X σ) i j := by exact_mod_cast h
          nlinarith
        · rw [mul_zero]; positivity
    _ = (D : ℝ) * (B.r i : ℝ) := by
        rw [← Finset.mul_sum]
        congr 1
        exact_mod_cast (X σ).property.1 i
    _ ≤ (D : ℝ) ^ 2 := by
        have : (B.r i : ℝ) ≤ D := by exact_mod_cast B.r_le i
        nlinarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]

theorem sum_cross_row_le (σ : Matching B) (j : Fin B.J) :
    ∑ b : RowSlot B, (if 0 < cell (X σ) b.1 j then (1 : ℝ) else 0) ≤ (D : ℝ) ^ 2 := by
  rw [Fintype.sum_sigma]
  calc _ = ∑ i, (B.r i : ℝ) * (if 0 < cell (X σ) i j then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ i, (D : ℝ) * (cell (X σ) i j : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have hr : (B.r i : ℝ) ≤ D := by exact_mod_cast B.r_le i
        split_ifs with h
        · have : (1 : ℝ) ≤ cell (X σ) i j := by exact_mod_cast h
          nlinarith
        · rw [mul_zero]; positivity
    _ = (D : ℝ) * (B.c j : ℝ) := by
        rw [← Finset.mul_sum]
        congr 1
        exact_mod_cast (X σ).property.2 j
    _ ≤ (D : ℝ) ^ 2 := by
        have : (B.c j : ℝ) ≤ D := by exact_mod_cast B.c_le j
        nlinarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]

/-- The number of ordered slot pairs whose swap changes `W` is at most `N (4T + 2D²)`. -/
theorem changed_pairs_le (σ : Matching B) :
    ∑ a : RowSlot B, ∑ b : RowSlot B,
      (if W (X (swapMatching σ a b)) ≠ W (X σ) then (1 : ℝ) else 0) ≤
      (B.N : ℝ) * (4 * (T (X σ) : ℝ) + 2 * (D : ℝ) ^ 2) := by
  have hN : (Fintype.card (RowSlot B) : ℝ) = B.N := by exact_mod_cast card_rowSlot B
  calc _ ≤ ∑ a : RowSlot B, ∑ b : RowSlot B,
        ((if 2 ≤ cell (X σ) a.1 (σ a).1 then (1 : ℝ) else 0) +
          (if 2 ≤ cell (X σ) b.1 (σ b).1 then 1 else 0) +
          (if 0 < cell (X σ) a.1 (σ b).1 then 1 else 0) +
          (if 0 < cell (X σ) b.1 (σ a).1 then 1 else 0)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => changed_indicator_le σ a b
    _ = (B.N : ℝ) * ∑ a : RowSlot B, (if 2 ≤ cell (X σ) a.1 (σ a).1 then (1 : ℝ) else 0) +
        (B.N : ℝ) * ∑ b : RowSlot B, (if 2 ≤ cell (X σ) b.1 (σ b).1 then (1 : ℝ) else 0) +
        ∑ a : RowSlot B, ∑ b : RowSlot B, (if 0 < cell (X σ) a.1 (σ b).1 then (1 : ℝ) else 0) +
        ∑ a : RowSlot B, ∑ b : RowSlot B,
          (if 0 < cell (X σ) b.1 (σ a).1 then (1 : ℝ) else 0) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
        rw [Finset.mul_sum]
    _ ≤ (B.N : ℝ) * (2 * T (X σ)) + (B.N : ℝ) * (2 * T (X σ)) +
        ∑ _a : RowSlot B, (D : ℝ) ^ 2 + ∑ _a : RowSlot B, (D : ℝ) ^ 2 := by
        have hN0 : (0 : ℝ) ≤ B.N := Nat.cast_nonneg _
        gcongr with a _ a _
        · exact sum_repeated_le σ
        · exact sum_repeated_le σ
        · exact sum_cross_col_le σ a.1
        · exact sum_cross_row_le σ (σ a).1
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
        ring

/-- `a(σ) = S_σ(A_σ)` with `A_σ = {τ : W(τ) ≠ W(σ)}`. -/
def changeProb (σ : Matching B) : ℝ :=
  ∑ τ, S B σ τ * (if W (X τ) ≠ W (X σ) then (1 : ℝ) else 0)

theorem changeProb_nonneg (σ : Matching B) : 0 ≤ changeProb σ :=
  Finset.sum_nonneg fun τ _ => mul_nonneg (S_nonneg B σ τ) (by split_ifs <;> norm_num)

/-- `a(σ) ≤ (2T + D²)/N`. -/
theorem changeProb_le (hN : 0 < B.N) (σ : Matching B) :
    changeProb σ ≤ (2 * (T (X σ) : ℝ) + (D : ℝ) ^ 2) / n B := by
  have hN0 : B.N ≠ 0 := by omega
  have hn : (0 : ℝ) < B.N := by exact_mod_cast hN
  unfold changeProb
  rw [S_sum_eq hN0 σ (fun τ => if W (X τ) ≠ W (X σ) then (1 : ℝ) else 0)]
  simp only [ne_eq, not_true_eq_false, if_false, zero_div, zero_add]
  rw [div_le_div_iff₀ (by positivity) (by unfold n; exact hn)]
  have h := changed_pairs_le σ
  simp only [ne_eq] at h
  unfold n
  nlinarith

/-! ### Reversing the endpoint and the two error sums -/

/-- `ν(σ) S(σ,τ) w_{στ} = ν(τ) S(τ,σ)`. -/
theorem reversal (σ τ : Matching B) :
    ν B σ * S B σ τ * ratio σ τ = ν B τ * S B τ σ := by
  have hu : u B σ = u B τ := rfl
  have hσ := (W_pos (X σ)).ne'
  have hZ := (Z_pos B).ne'
  unfold ν ratio
  rw [S_symm B σ τ, hu]
  field_simp
  ring

theorem ν_nonneg (σ : Matching B) : 0 ≤ ν B σ := (ν_prob B).1 σ

theorem first_sum_eq (f : Ω B → ℝ) :
    ∑ σ, ∑ τ, ν B σ * S B σ τ * ratio σ τ * f (X τ) *
        (if W (X τ) ≠ W (X σ) then (1 : ℝ) else 0) =
      ∑ τ, ν B τ * f (X τ) * changeProb τ := by
  simp_rw [reversal]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro τ _
  unfold changeProb
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have hc : (if W (X τ) ≠ W (X σ) then (1 : ℝ) else 0) =
      (if W (X σ) ≠ W (X τ) then (1 : ℝ) else 0) := by
    by_cases h : W (X σ) = W (X τ)
    · rw [if_neg (not_not.mpr h.symm), if_neg (not_not.mpr h)]
    · rw [if_pos (Ne.symm h), if_pos h]
  rw [hc]
  ring

theorem second_sum_eq (f : Ω B → ℝ) :
    ∑ σ, ∑ τ, ν B σ * S B σ τ * ratio σ τ * f (X τ) * changeProb σ =
      ∑ τ, ν B τ * f (X τ) * ∑ σ, S B τ σ * changeProb σ := by
  simp_rw [reversal]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  ring

theorem S_changeProb_le (hN : 0 < B.N) (τ : Matching B) :
    ∑ σ, S B τ σ * changeProb σ ≤
      (2 * (T (X τ) : ℝ) + (4 + (D : ℝ) ^ 2)) / n B := by
  have hn : 0 < n B := by unfold n; exact_mod_cast hN
  calc ∑ σ, S B τ σ * changeProb σ ≤
        ∑ σ, S B τ σ * ((2 * (T (X τ) : ℝ) + (4 + (D : ℝ) ^ 2)) / n B) := by
        apply Finset.sum_le_sum
        intro σ _
        by_cases h : S B τ σ = 0
        · simp [h]
        apply mul_le_mul_of_nonneg_left _ (S_nonneg B τ σ)
        refine (changeProb_le hN σ).trans ?_
        apply div_le_div_of_nonneg_right _ hn.le
        have hT : (T (X σ) : ℝ) ≤ T (X τ) + 2 := by exact_mod_cast T_support_le h
        linarith
    _ = _ := by rw [← Finset.sum_mul, S_row_sum, one_mul]

/-- Pull a bound `h(τ) ≤ g(X τ)/N` through `ν` and project to `π`. -/
theorem ν_sum_le {f g : Ω B → ℝ} {h : Matching B → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hh : ∀ τ, h τ ≤ g (X τ) / n B) :
    ∑ τ, ν B τ * f (X τ) * h τ ≤ E (π : Ω B → ℝ) (fun x => f x * g x) / n B := by
  rw [← C2.projected_ν_expectation_eq, E, Finset.sum_div]
  apply Finset.sum_le_sum
  intro τ _
  have h := mul_le_mul_of_nonneg_left (hh τ) (mul_nonneg (ν_nonneg τ) (hf (X τ)))
  calc _ ≤ _ := h
    _ = _ := by ring

/-- First error sum: `≤ Eπ[f (2T + D²)]/N`. -/
theorem first_sum_le (hN : 0 < B.N) {f : Ω B → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ σ, ∑ τ, ν B σ * S B σ τ * ratio σ τ * f (X τ) *
        (if W (X τ) ≠ W (X σ) then (1 : ℝ) else 0) ≤
      E (π : Ω B → ℝ) (fun x => f x * (2 * (T x : ℝ) + (D : ℝ) ^ 2)) / n B := by
  rw [first_sum_eq]
  exact ν_sum_le hf (changeProb_le hN)

/-- Second error sum: `≤ Eπ[f (2T + 4 + D²)]/N`. -/
theorem second_sum_le (hN : 0 < B.N) {f : Ω B → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ σ, ∑ τ, ν B σ * S B σ τ * ratio σ τ * f (X τ) * changeProb σ ≤
      E (π : Ω B → ℝ) (fun x => f x * (2 * (T x : ℝ) + (4 + (D : ℝ) ^ 2))) / n B := by
  rw [second_sum_eq]
  exact ν_sum_le hf (S_changeProb_le hN)

theorem E_affine (f : Ω B → ℝ) (p q : ℝ) :
    E (π : Ω B → ℝ) (fun x => f x * (p * (T x : ℝ) + q)) =
      p * E π (fun x => f x * T x) + q * E π f := by
  simp only [E, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem E_nonneg {g : Ω B → ℝ} (hg : ∀ x, 0 ≤ g x) : 0 ≤ E (π : Ω B → ℝ) g :=
  Finset.sum_nonneg fun x _ => mul_nonneg (π_nonneg x) (hg x)

/-- After multiplying by `2(N-1)`: `s ≤ A/N` gives `2(N-1)s ≤ 2A`. -/
theorem two_mul_pred_le (hN : 0 < B.N) {s A : ℝ} (hA : 0 ≤ A) (hs : s ≤ A / n B) :
    2 * (n B - 1) * s ≤ 2 * A := by
  have hn : (1 : ℝ) ≤ n B := by unfold n; exact_mod_cast hN
  have h1 : 2 * (n B - 1) * s ≤ 2 * (n B - 1) * (A / n B) :=
    mul_le_mul_of_nonneg_left hs (by linarith)
  have h2 : 2 * (n B - 1) * (A / n B) ≤ 2 * A := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- The first error after the factor `2(N-1)`: `≤ (2D²+8)(Eπ f + Eπ(fT))`. -/
theorem first_error_le (hN : 0 < B.N) {f : Ω B → ℝ} (hf : ∀ x, 0 ≤ f x) :
    2 * (n B - 1) * ∑ σ, ∑ τ, ν B σ * S B σ τ * ratio σ τ * f (X τ) *
        (if W (X τ) ≠ W (X σ) then (1 : ℝ) else 0) ≤
      (2 * (D : ℝ) ^ 2 + 8) * (E (π : Ω B → ℝ) f + E π (fun x => f x * T x)) := by
  have hfT : 0 ≤ E (π : Ω B → ℝ) (fun x => f x * T x) :=
    E_nonneg fun x => mul_nonneg (hf x) (Nat.cast_nonneg _)
  have hf0 : 0 ≤ E (π : Ω B → ℝ) f := E_nonneg hf
  have hA : 0 ≤ E (π : Ω B → ℝ) (fun x => f x * (2 * (T x : ℝ) + (D : ℝ) ^ 2)) :=
    E_nonneg fun x => mul_nonneg (hf x) (by positivity)
  refine (two_mul_pred_le hN hA (first_sum_le hN hf)).trans ?_
  rw [E_affine]
  nlinarith [sq_nonneg (D : ℝ)]

/-- The second error after the factor `2(N-1)`: `≤ (2D²+8)(Eπ f + Eπ(fT))`. -/
theorem second_error_le (hN : 0 < B.N) {f : Ω B → ℝ} (hf : ∀ x, 0 ≤ f x) :
    2 * (n B - 1) * ∑ σ, ∑ τ, ν B σ * S B σ τ * ratio σ τ * f (X τ) * changeProb σ ≤
      (2 * (D : ℝ) ^ 2 + 8) * (E (π : Ω B → ℝ) f + E π (fun x => f x * T x)) := by
  have hfT : 0 ≤ E (π : Ω B → ℝ) (fun x => f x * T x) :=
    E_nonneg fun x => mul_nonneg (hf x) (Nat.cast_nonneg _)
  have hf0 : 0 ≤ E (π : Ω B → ℝ) f := E_nonneg hf
  have hA : 0 ≤ E (π : Ω B → ℝ) (fun x => f x * (2 * (T x : ℝ) + (4 + (D : ℝ) ^ 2))) :=
    E_nonneg fun x => mul_nonneg (hf x) (by positivity)
  refine (two_mul_pred_le hN hA (second_sum_le hN hf)).trans ?_
  rw [E_affine]
  nlinarith [sq_nonneg (D : ℝ)]

end DG.I2

#print axioms DG.I2.W_le_pow_T
#print axioms DG.I2.Z_le_E_pow_T
#print axioms DG.I2.E_pow_T_le
#print axioms DG.I2.Z_bounds_const
#print axioms DG.I2.W_adj_le
#print axioms DG.I2.ratio_le
#print axioms DG.I2.inv_le_ratio
#print axioms DG.I2.abs_log_E_le
#print axioms DG.I2.changeProb_le
#print axioms DG.I2.reversal
#print axioms DG.I2.first_sum_le
#print axioms DG.I2.second_sum_le
#print axioms DG.I2.first_error_le
#print axioms DG.I2.second_error_le
