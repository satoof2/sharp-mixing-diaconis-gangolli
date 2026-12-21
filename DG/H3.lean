import DG.SlotKernel

noncomputable section
open scoped BigOperators
namespace DG.H3

variable {D : ℕ} {B : Margins D}

theorem swapMatching_eq_self_iff (σ : Matching B) (a b : RowSlot B) :
    swapMatching σ a b = σ ↔ a = b := by
  constructor
  · intro h
    have h' := Equiv.congr_fun h a
    have : σ b = σ a := by simpa [swapMatching] using h'
    exact (σ.injective this).symm
  · rintro rfl
    exact DG.swapMatching_self σ a

theorem ordered_pair_count (a b : RowSlot B) (hab : a ≠ b) :
    (∑ i : RowSlot B, ∑ j : RowSlot B,
      if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then (1 : ℝ) else 0) = 2 := by
  classical
  have hi (i j : RowSlot B) :
      (if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then (1 : ℝ) else 0) =
      (if i = a ∧ j = b then 1 else 0) + (if i = b ∧ j = a then 1 else 0) := by
    split_ifs <;> simp_all
  simp_rw [hi, ite_and, Finset.sum_add_distrib]
  norm_num

theorem replacement_transposition_probability (a b : RowSlot B) (hab : a ≠ b)
    :
    (∑ i : RowSlot B, ∑ j : RowSlot B,
      if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then (1 : ℝ) else 0) /
        (2 * (B.N : ℝ)^2) = 1 / (B.N : ℝ)^2 := by
  rw [ordered_pair_count a b hab]
  ring

theorem symmetric (σ τ : Matching B) : S B σ τ = S B τ σ :=
  S_symm B σ τ

theorem center_le_two_S (σ : Matching B) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    1 / (ℓ : ℝ) ≤ 2 * S B σ σ := by
  have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have h := S_lazy B σ
  have : 1 / (ℓ : ℝ) ≤ 1 := (div_le_one (by linarith)).2 hl
  linarith

local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable

theorem swap_count (σ : Matching B) (a b : RowSlot B) (hab : a ≠ b) :
    (∑ i : RowSlot B, ∑ j : RowSlot B,
      if swapMatching σ i j = swapMatching σ a b then (1 : ℝ) else 0) = 2 := by
  have aux (i j : RowSlot B) :
      swapMatching σ i j = swapMatching σ a b ↔
      (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
    constructor
    · intro h
      have ha := σ.injective (show σ (Equiv.swap i j a) = σ b by
        simpa [swapMatching] using Equiv.congr_fun h a)
      rw [Equiv.swap_apply_def] at ha
      split_ifs at ha with hi hj
      · exact Or.inl ⟨hi.symm, ha⟩
      · exact Or.inr ⟨ha, hj.symm⟩
      · exact (hab ha).elim
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · rfl
      · simp [swapMatching, Equiv.swap_comm i j]
  simp only [aux]
  exact ordered_pair_count a b hab

theorem S_swap (σ : Matching B) (a b : RowSlot B) (hab : a ≠ b) :
    S B σ (swapMatching σ a b) = 1 / (B.N : ℝ)^2 := by
  have hn : B.N ≠ 0 := by
    rw [← card_rowSlot]
    exact (Fintype.card_pos_iff.mpr ⟨a⟩).ne'
  have hs : σ ≠ swapMatching σ a b :=
    Ne.symm (mt (swapMatching_eq_self_iff σ a b).mp hab)
  simp only [S, hn, hs, if_false, zero_add, swap_count σ a b hab]
  ring

abbrev Order (B : Margins D) := Fin B.N ≃ RowSlot B

private theorem pair_sum (f : RowSlot B → RowSlot B → ℝ) (hf : ∀ a, f a a = 0)
    (k j : Fin B.N) (h : k ≠ j) :
    (∑ o : Order B, f (o k) (o j)) * ((B.N : ℝ) * (B.N - 1 : ℝ)) =
      (Fintype.card (Order B) : ℝ) * ∑ a, ∑ b, f a b := by
  let g := fun i l : Fin B.N => ∑ o : Order B, f (o i) (o l)
  have same (i l : Fin B.N) (hil : i ≠ l) : g i l = g k j := by
    let p := Equiv.swap k i
    have hp : p j ≠ i := by
      rw [← show p k = i from Equiv.swap_apply_left _ _]
      exact p.injective.ne h.symm
    let q := p.trans (Equiv.swap (p j) l)
    have hk : q k = i := by
      change Equiv.swap (p j) l (p k) = i
      rw [show p k = i from Equiv.swap_apply_left _ _,
        Equiv.swap_apply_of_ne_of_ne hp.symm hil]
    have hj : q j = l := Equiv.swap_apply_left _ _
    have e := (Equiv.equivCongr q.symm (Equiv.refl (RowSlot B))).sum_comp
      (fun o : Order B => f (o k) (o j))
    change (∑ o : Order B, f (o (q k)) (o (q j))) = g k j at e
    rwa [hk,hj] at e
  have row (i : Fin B.N) : ∑ l, g i l = (B.N - 1 : ℝ) * g k j := by
    have r := Finset.sum_erase_eq_sub (f := g i) (Finset.mem_univ i)
    rw [show g i i = 0 by simp [g,hf], sub_zero] at r
    rw [← r, Finset.sum_congr rfl (fun l hl => same i l (Finset.mem_erase.mp hl).1.symm)]
    simp [Finset.card_erase_of_mem, Nat.cast_sub (show 1 ≤ B.N by omega)]
  calc
    _ = ∑ i, ∑ l, g i l := by simp only [row, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; unfold g; ring
    _ = _ := by
      unfold g
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin B.N)))
        (t := (Finset.univ : Finset (Order B)))]
      have e (o : Order B) : (∑ i, ∑ l, f (o i) (o l)) = ∑ a, ∑ b, f a b := by
        simp_rw [o.sum_comp (f _)]
        exact o.sum_comp (fun a => ∑ b, f a b)
      simp [e]

/-- Choose uniformly among the current index and all later indices. -/
def stepLaw (o : Order B) (k : Fin B.N) (σ τ : Matching B) : ℝ :=
  ((if σ = τ then 1 else 0) + ∑ j ∈ Finset.Ioi k,
    if swapMatching σ (o k) (o j) = τ then (1 : ℝ) else 0) / (↑(B.N - k.val) : ℝ)

def orderLaw (k : Fin B.N) (σ τ : Matching B) : ℝ :=
  (∑ o : Order B, stepLaw o k σ τ) / Fintype.card (Order B)

private theorem orders_pos (B : Margins D) : 0 < (Fintype.card (Order B) : ℝ) := by
  have h : Nonempty (Order B) :=
    ⟨Fintype.equivOfCardEq ((Fintype.card_fin _).trans (card_rowSlot B).symm)⟩
  exact_mod_cast Fintype.card_pos_iff.mpr h

theorem orderLaw_center (k : Fin B.N) (σ : Matching B) :
    orderLaw k σ σ = 1 / (↑(B.N - k.val) : ℝ) := by
  have e (o : Order B) : stepLaw o k σ σ = 1 / (↑(B.N - k.val) : ℝ) := by
    unfold stepLaw
    rw [Finset.sum_eq_zero (fun j hj => if_neg (mt
      (swapMatching_eq_self_iff σ (o k) (o j)).mp
      (o.injective.ne (Finset.mem_Ioi.mp hj).ne))), if_pos rfl, add_zero]
  unfold orderLaw
  simp_rw [e]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _
    (orders_pos B).ne']

theorem orderLaw_off (k : Fin B.N) (σ τ : Matching B) (h : σ ≠ τ) :
    orderLaw k σ τ =
      ((↑(B.N - k.val) : ℝ) - 1) *
        (∑ a : RowSlot B, ∑ b : RowSlot B,
          if swapMatching σ a b = τ then (1 : ℝ) else 0) /
        (↑(B.N - k.val) * ((B.N : ℝ) * (B.N - 1 : ℝ))) := by
  let f := fun a b : RowSlot B => if swapMatching σ a b = τ then (1 : ℝ) else 0
  have hf : ∀ a, f a a = 0 := by simp [f,swapMatching_self,h]
  have e (j : Fin B.N) (hj : j ∈ Finset.Ioi k) :
      (∑ o : Order B, f (o k) (o j)) =
        (Fintype.card (Order B) : ℝ) * (∑ a, ∑ b, f a b) /
          ((B.N : ℝ) * (B.N - 1 : ℝ)) := by
    have lt := Finset.mem_Ioi.mp hj
    have hn : (1 : ℝ) < B.N := by exact_mod_cast (show 1 < B.N by omega)
    exact (eq_div_iff (mul_pos (by linarith) (sub_pos.mpr hn)).ne').mpr
      (pair_sum f hf k j lt.ne)
  unfold orderLaw stepLaw
  simp only [if_neg h, zero_add, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul, Fin.card_Ioi,
    show B.N - 1 - k.val = B.N - k.val - 1 by omega,
    Nat.cast_sub (show 1 ≤ B.N - k.val by omega), Nat.cast_one]
  unfold f
  have hc := (orders_pos B).ne'
  simp only [div_eq_mul_inv, mul_inv_rev]
  conv_rhs =>
    rw [← one_mul (_ * _ * _)]
    lhs
    rw [← mul_inv_cancel₀ hc]
  ring

theorem orderLaw_swap (k : Fin B.N) (σ : Matching B) (a b : RowSlot B) (hab : a ≠ b) :
    orderLaw k σ (swapMatching σ a b) =
      2 * ((↑(B.N - k.val) : ℝ) - 1) /
        (↑(B.N - k.val) * B.N * (B.N - 1 : ℝ)) := by
  rw [orderLaw_off k σ _ (Ne.symm (mt (swapMatching_eq_self_iff σ a b).mp hab)),
    swap_count σ a b hab, mul_comm _ (2 : ℝ), ← mul_assoc]

private theorem coefficient_le (n l x : ℝ) (hl : 1 ≤ l) (hn : l ≤ n) (hx : 0 ≤ x) :
    (l - 1) * x / (l * (n * (n - 1))) ≤ 2 * (x / (2 * n^2)) := by
  rcases (hl.trans hn).eq_or_lt with e | e
  · rw [← e]
    norm_num
    positivity
  have hp : 0 < n := by linarith
  have hq : 0 < l := by linarith
  have hr : 0 < n - 1 := by linarith
  rw [show 2 * (x / (2 * n^2)) = x / n^2 by ring]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hn) (mul_nonneg hx hp.le)]

theorem orderLaw_le_two_S (k : Fin B.N) (σ τ : Matching B) :
    orderLaw k σ τ ≤ 2 * S B σ τ := by
  by_cases h : σ = τ
  · subst τ
    rw [orderLaw_center]
    exact center_le_two_S σ _ (by omega)
  rw [orderLaw_off k σ τ h]
  simp only [S, show B.N ≠ 0 from (Nat.zero_lt_of_lt k.isLt).ne', h, if_false, zero_add]
  apply coefficient_le
  · exact_mod_cast (show 1 ≤ B.N - k.val by omega)
  · exact_mod_cast Nat.sub_le B.N k.val
  · positivity

end DG.H3
