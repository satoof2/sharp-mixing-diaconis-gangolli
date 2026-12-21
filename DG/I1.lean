import DG.B3
import DG.SlotSurjection
import DG.Pushforward
import Mathlib.GroupTheory.Perm.Sign

noncomputable section
open scoped BigOperators
namespace DG.I1
variable {D : ℕ} {B : Margins D}

 def loc (σ : Matching B) (a : RowSlot B) : Fin B.I × Fin B.J :=
  (a.1, (σ a).1)

 def cellSlots (σ : Matching B) (e : Fin B.I × Fin B.J) : Finset (RowSlot B) := by
  classical
  exact Finset.univ.filter (fun a => loc σ a = e)

 theorem card_cellSlots (σ : Matching B) (i : Fin B.I) (j : Fin B.J) :
    (cellSlots σ (i,j)).card = cell (X σ) i j := by
  classical
  simp only [cellSlots, Finset.card_filter, cell_X, slotTable]
  rw [Fintype.sum_sigma]
  simp only [loc, Prod.mk.injEq, Finset.card_filter]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

 theorem cellSlots_disjoint (σ : Matching B) {e f : Fin B.I × Fin B.J} (h : e ≠ f) :
    Disjoint (cellSlots σ e) (cellSlots σ f) := by
  classical
  apply Finset.disjoint_left.mpr
  intro a ha hb
  exact h ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)

 theorem swapMatching_apply_left (σ : Matching B) (a b : RowSlot B) :
    swapMatching σ a b a = σ b := by
  classical
  simp [swapMatching]

 theorem swapMatching_apply_right (σ : Matching B) (a b : RowSlot B) :
    swapMatching σ a b b = σ a := by
  classical
  simp [swapMatching]

 theorem swapMatching_apply_other (σ : Matching B) {a b c : RowSlot B}
    (ha : c ≠ a) (hb : c ≠ b) : swapMatching σ a b c = σ c := by
  classical
  simp [swapMatching, Equiv.swap_apply_of_ne_of_ne ha hb]

 theorem projected_S_prob (σ : Matching B) : Prob (pushforward X (S B σ)) :=
  pushforward_prob X (S B σ) (S_markov B σ)

 theorem projected_S_expectation (σ : Matching B) (f : Ω B → ℝ) :
    E (pushforward X (S B σ)) f = E (S B σ) (fun τ => f (X τ)) :=
  E_pushforward X (S B σ) f

 theorem projected_S_entropy (σ : Matching B) (f : Ω B → ℝ) :
    Ent (pushforward X (S B σ)) f = Ent (S B σ) (fun τ => f (X τ)) := by
  simp only [Ent, E_pushforward]

 theorem cell_eq_sum (σ : Matching B) (i : Fin B.I) (j : Fin B.J) :
    (cell (X σ) i j : ℤ) =
      ∑ a : RowSlot B, if a.1 = i ∧ (σ a).1 = j then (1 : ℤ) else 0 := by
  classical
  rw [← card_cellSlots σ i j]
  simp only [cellSlots, Finset.card_filter, loc, Prod.mk.injEq, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

 theorem swap_cell_difference (σ : Matching B) (a b : RowSlot B)
    (i : Fin B.I) (j : Fin B.J) :
    (cell (X (swapMatching σ a b)) i j : ℤ) - cell (X σ) i j =
      (if a.1 = i ∧ (σ b).1 = j then 1 else 0) +
      (if b.1 = i ∧ (σ a).1 = j then 1 else 0) -
      (if a.1 = i ∧ (σ a).1 = j then 1 else 0) -
      (if b.1 = i ∧ (σ b).1 = j then 1 else 0) := by
  classical
  by_cases hab : a = b
  · subst b
    rw [swapMatching_self]
    omega
  rw [cell_eq_sum, cell_eq_sum, ← Finset.sum_sub_distrib]
  have ht : ∀ c : RowSlot B,
      ((if c.1 = i ∧ (swapMatching σ a b c).1 = j then (1 : ℤ) else 0) -
       (if c.1 = i ∧ (σ c).1 = j then 1 else 0)) =
      (if c = a then
        (if a.1 = i ∧ (σ b).1 = j then 1 else 0) -
        (if a.1 = i ∧ (σ a).1 = j then 1 else 0) else 0) +
      (if c = b then
        (if b.1 = i ∧ (σ a).1 = j then 1 else 0) -
        (if b.1 = i ∧ (σ b).1 = j then 1 else 0) else 0) := by
    intro c
    by_cases hca : c = a
    · subst c
      simp [swapMatching_apply_left, hab]
    by_cases hcb : c = b
    · subst c
      simp [swapMatching_apply_right, hab, Ne.symm hab]
    simp [swapMatching_apply_other σ hca hcb, hca, hcb]
  simp_rw [ht]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

 theorem ordered_cell_pairs_card (σ : Matching B)
    (e f : Fin B.I × Fin B.J) (hef : e ≠ f) :
    ((cellSlots σ e ×ˢ cellSlots σ f) ∪
      (cellSlots σ f ×ˢ cellSlots σ e)).card =
      2 * cell (X σ) e.1 e.2 * cell (X σ) f.1 f.2 := by
  classical
  have hd : Disjoint (cellSlots σ e ×ˢ cellSlots σ f)
      (cellSlots σ f ×ˢ cellSlots σ e) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact Finset.disjoint_left.mp (cellSlots_disjoint σ hef)
      (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hq).1
  rw [Finset.card_union_of_disjoint hd]
  simp only [Finset.card_product]
  rw [card_cellSlots σ e.1 e.2, card_cellSlots σ f.1 f.2]
  ring

 theorem X_swap_eq_of_same_row (σ : Matching B) (a b : RowSlot B)
    (h : a.1 = b.1) : X (swapMatching σ a b) = X σ := by
  apply Subtype.ext
  funext i j
  apply Fin.ext
  have hd := swap_cell_difference σ a b i j
  rw [h] at hd
  have hc : cell (X (swapMatching σ a b)) i j = cell (X σ) i j := by omega
  exact hc

 theorem X_swap_eq_of_same_col (σ : Matching B) (a b : RowSlot B)
    (h : (σ a).1 = (σ b).1) : X (swapMatching σ a b) = X σ := by
  apply Subtype.ext
  funext i j
  apply Fin.ext
  have hd := swap_cell_difference σ a b i j
  rw [h] at hd
  have hc : cell (X (swapMatching σ a b)) i j = cell (X σ) i j := by omega
  exact hc

open B3

private theorem expand_delta (r : Rectangle B) (s : Bool) (i : Fin B.I) (j : Fin B.J) :
    delta r s i j = (if s then 1 else -1) *
      (((if r.i = i ∧ r.j = j then 1 else 0) +
        (if r.i' = i ∧ r.j' = j then 1 else 0)) -
       ((if r.i = i ∧ r.j' = j then 1 else 0) +
        (if r.i' = i ∧ r.j = j then 1 else 0))) := by
  have split_pair (u v : Fin B.J) :
      (if i = r.i ∧ j = u ∨ i = r.i' ∧ j = v then (1 : ℤ) else 0) =
        (if r.i = i ∧ u = j then 1 else 0) + (if r.i' = i ∧ v = j then 1 else 0) := by
    by_cases h : i = r.i
    · subst i
      simp [r.hi.ne, r.hi.ne.symm, eq_comm]
    · simp [h, Ne.symm h, eq_comm]
  unfold delta
  rw [split_pair, split_pair]

theorem swap_adj (σ : Matching B) (a b : RowSlot B)
    (hi : a.1 ≠ b.1) (hj : (σ a).1 ≠ (σ b).1) :
    Adj (X σ) (X (swapMatching σ a b)) := by
  suffices ∃ r : Rectangle B, ∃ s : Bool, ∀ i j,
      (cell (X (swapMatching σ a b)) i j : ℤ) - cell (X σ) i j = delta r s i j by
    obtain ⟨r,s,h⟩ := this
    exact ⟨r,s,fun i j => by rw [← h]; omega, fun i j => by rw [← h]; omega⟩
  rcases lt_or_gt_of_ne hi with hi | hi <;> rcases lt_or_gt_of_ne hj with hj | hj
  · refine ⟨⟨a.1,b.1,(σ a).1,(σ b).1,hi,hj⟩,false,?_⟩
    intro i j
    simp only [swap_cell_difference, expand_delta, Bool.false_eq_true, if_false]
    ring
  · refine ⟨⟨a.1,b.1,(σ b).1,(σ a).1,hi,hj⟩,true,?_⟩
    intro i j
    simp only [swap_cell_difference, expand_delta, if_true]
    ring
  · refine ⟨⟨b.1,a.1,(σ a).1,(σ b).1,hi,hj⟩,true,?_⟩
    intro i j
    simp only [swap_cell_difference, expand_delta, if_true]
    ring
  · refine ⟨⟨b.1,a.1,(σ b).1,(σ a).1,hi,hj⟩,false,?_⟩
    intro i j
    simp only [swap_cell_difference, expand_delta, Bool.false_eq_true, if_false]
    ring

theorem swap_eq_or_adj (σ : Matching B) (a b : RowSlot B) :
    X (swapMatching σ a b) = X σ ∨ Adj (X σ) (X (swapMatching σ a b)) := by
  by_cases hi : a.1 = b.1
  · exact Or.inl (X_swap_eq_of_same_row σ a b hi)
  by_cases hj : (σ a).1 = (σ b).1
  · exact Or.inl (X_swap_eq_of_same_col σ a b hj)
  exact Or.inr (swap_adj σ a b hi hj)

theorem connected (x y : Ω B) : Relation.ReflTransGen Adj x y := by
  obtain ⟨σ,rfl⟩ := X_surjective B x
  obtain ⟨τ,rfl⟩ := X_surjective B y
  suffices ∀ p : Equiv.Perm (RowSlot B),
      Relation.ReflTransGen Adj (X σ) (X (p.trans σ)) by
    have he : (τ.trans σ.symm).trans σ = τ := by
      exact Equiv.ext (fun a => σ.apply_symm_apply (τ a))
    rw [← he]
    exact this (τ.trans σ.symm)
  intro p
  induction p using Equiv.Perm.swap_induction_on' with
  | one => exact .refl
  | mul_swap p a b _ ih =>
    change Relation.ReflTransGen Adj (X σ) (X (swapMatching (p.trans σ) a b))
    rcases swap_eq_or_adj (p.trans σ) a b with h | h
    · rwa [h]
    · exact ih.tail h

theorem swap_decreasing (σ : Matching B) (a b : RowSlot B)
    (ha : Adj (X σ) (X (swapMatching σ a b))) :
    decreasing (X σ) (X (swapMatching σ a b)) = {loc σ a, loc σ b} := by
  have hi : a.1 ≠ b.1 := fun h =>
    (B1.ne_of_adj ha) (X_swap_eq_of_same_row σ a b h).symm
  have hj : (σ a).1 ≠ (σ b).1 := fun h =>
    (B1.ne_of_adj ha) (X_swap_eq_of_same_col σ a b h).symm
  apply decreasing_eq_pair ha (fun h => hi (congrArg Prod.fst h))
  · have hd := swap_cell_difference σ a b a.1 (σ a).1
    simp only [hi.symm,hj.symm,and_false,false_and,and_self,if_false,if_true] at hd
    simp only [decreasing, Finset.mem_filter, Finset.mem_univ, true_and, loc]
    omega
  · have hd := swap_cell_difference σ a b b.1 (σ b).1
    simp only [hi,hj,and_false,false_and,and_self,if_false,if_true] at hd
    simp only [decreasing, Finset.mem_filter, Finset.mem_univ, true_and, loc]
    omega

theorem swap_target_iff (σ : Matching B) {y : Ω B} (hy : Adj (X σ) y)
    {e f : Fin B.I × Fin B.J} (hp : decreasing (X σ) y = {e,f})
    (hi : e.1 ≠ f.1) (hj : e.2 ≠ f.2) (a b : RowSlot B) :
    X (swapMatching σ a b) = y ↔
      (loc σ a = e ∧ loc σ b = f) ∨ (loc σ a = f ∧ loc σ b = e) := by
  constructor
  · rintro rfl
    have h := (swap_decreasing σ a b hy).symm.trans hp
    have he : e ∈ ({loc σ a,loc σ b} : Finset _) := by rw [h]; simp
    have hf : f ∈ ({loc σ a,loc σ b} : Finset _) := by rw [h]; simp
    have hef : e ≠ f := fun h => hi (congrArg Prod.fst h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at he hf
    rcases he with he | he <;> rcases hf with hf | hf
    · exact (hef (he.trans hf.symm)).elim
    · exact Or.inl ⟨he.symm,hf.symm⟩
    · exact Or.inr ⟨hf.symm,he.symm⟩
    · exact (hef (he.trans hf.symm)).elim
  · intro h
    have sep : (loc σ a).1 ≠ (loc σ b).1 ∧ (loc σ a).2 ≠ (loc σ b).2 := by
      rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [ha,hb]
      · exact ⟨hi,hj⟩
      · exact ⟨hi.symm,hj.symm⟩
    have ha := swap_adj σ a b sep.1 sep.2
    apply eq_of_decreasing_eq ha hy
    rw [swap_decreasing σ a b ha,hp]
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂]
    exact Finset.pair_comm _ _

def pairs (σ : Matching B) (y : Ω B) :=
  Finset.univ.filter (fun p : RowSlot B × RowSlot B => X (swapMatching σ p.1 p.2) = y)

theorem pairs_card (σ : Matching B) {y : Ω B} (hy : Adj (X σ) y)
    {e f : Fin B.I × Fin B.J} (hp : decreasing (X σ) y = {e,f})
    (hi : e.1 ≠ f.1) (hj : e.2 ≠ f.2) :
    (pairs σ y).card = 2 * cell (X σ) e.1 e.2 * cell (X σ) f.1 f.2 := by
  rw [← ordered_cell_pairs_card σ e f (fun h => hi (congrArg Prod.fst h))]
  congr 1
  ext ⟨a,b⟩
  simp only [pairs, cellSlots, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_product, swap_target_iff σ hy hp hi hj]

theorem projected_S_off (σ : Matching B) {y : Ω B} (h : X σ ≠ y) :
    pushforward X (S B σ) y = ((pairs σ y).card : ℝ) / (2 * n B ^ 2) := by
  classical
  have count : ((pairs σ y).card : ℝ) =
      ∑ a : RowSlot B, ∑ b : RowSlot B,
        if X (swapMatching σ a b) = y then (1 : ℝ) else 0 := by
    simp only [pairs, Finset.card_filter, Fintype.sum_prod_type, Nat.cast_sum,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [count]
  by_cases hn : B.N = 0
  · simp only [pushforward,S,hn,n,if_true,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),
      mul_zero,div_zero]
    apply Finset.sum_eq_zero
    intro τ _
    by_cases he : σ = τ
    · subst τ
      simp [h]
    · simp [he]
  have term (τ : Matching B) :
      (if X τ = y then S B σ τ else 0) =
        (∑ a : RowSlot B, ∑ b : RowSlot B,
          if swapMatching σ a b = τ then
            (if X (swapMatching σ a b) = y then (1 : ℝ) else 0) else 0) /
          (2 * n B ^ 2) := by
    have aux (a b : RowSlot B) :
        (if swapMatching σ a b = τ then
          (if X (swapMatching σ a b) = y then (1 : ℝ) else 0) else 0) =
        (if X τ = y then (if swapMatching σ a b = τ then (1 : ℝ) else 0) else 0) := by
      by_cases he : swapMatching σ a b = τ <;> simp [he]
    simp_rw [aux]
    by_cases ht : X τ = y
    · have hs : σ ≠ τ := fun e => h ((congrArg X e).trans ht)
      simp [S, hn, ht, hs, n]
    · simp [ht]
  unfold pushforward
  simp_rw [term, div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Matching B)))]
  simp

theorem projected_S_adj (σ : Matching B) {y : Ω B} (hy : Adj (X σ) y)
    {e f : Fin B.I × Fin B.J} (hp : decreasing (X σ) y = {e,f})
    (hi : e.1 ≠ f.1) (hj : e.2 ≠ f.2) :
    pushforward X (S B σ) y =
      (cell (X σ) e.1 e.2 : ℝ) * cell (X σ) f.1 f.2 / n B ^ 2 := by
  rw [projected_S_off σ (B1.ne_of_adj hy), pairs_card σ hy hp hi hj]
  push_cast
  ring

theorem projected_S_nonadj (σ : Matching B) {y : Ω B}
    (hne : X σ ≠ y) (hy : ¬ Adj (X σ) y) :
    pushforward X (S B σ) y = 0 := by
  have hem : pairs σ y = ∅ := by
    apply Finset.eq_empty_of_forall_not_mem
    intro p hm
    have he := (Finset.mem_filter.mp hm).2
    rcases swap_eq_or_adj σ p.1 p.2 with h | h
    · exact hne (h.symm.trans he)
    · exact hy (he ▸ h)
  rw [projected_S_off σ hne, hem, Finset.card_empty, Nat.cast_zero, zero_div]

theorem projected_S_le_off (σ : Matching B) {y : Ω B} (hne : X σ ≠ y) :
    pushforward X (S B σ) y ≤ (D : ℝ)^2 * Q B (X σ) y := by
  by_cases hy : Adj (X σ) y
  · obtain ⟨e,f,hp,hi,hj,_,_⟩ := adj_positive_pair hy
    rw [projected_S_adj σ hy hp hi hj, Q, KF_adj hy, ← mul_div_assoc, mul_one]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [sq]
    exact_mod_cast Nat.mul_le_mul (cell_le (X σ) e.1 e.2) (cell_le (X σ) f.1 f.2)
  · simp [projected_S_nonadj σ hne hy, Q, KF, hne, hy]

theorem projected_S_le (σ : Matching B) (y : Ω B) :
    pushforward X (S B σ) y ≤ max ((D : ℝ)^2) 2 * Q B (X σ) y := by
  by_cases h : X σ = y
  · subst y
    have hq : 1 / 2 ≤ Q B (X σ) (X σ) := by
      by_cases hn : B.N = 0
      · norm_num [Q, KF, n, hn]
      · have hn' : 0 < n B := by unfold n; exact_mod_cast Nat.pos_of_ne_zero hn
        exact KF_lazy _ (by positivity) le_rfl
    have hp := projected_S_prob σ
    calc
      _ ≤ ∑ z, pushforward X (S B σ) z :=
        Finset.single_le_sum (fun z _ => hp.1 z) (Finset.mem_univ _)
      _ = 1 := hp.2
      _ ≤ 2 * Q B (X σ) (X σ) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  · apply (projected_S_le_off σ h).trans
    apply mul_le_mul_of_nonneg_right (le_max_left _ _)
    unfold Q KF
    rw [if_neg h]
    split <;> positivity

end DG.I1

#print axioms DG.I1.swap_cell_difference
#print axioms DG.I1.ordered_cell_pairs_card
#print axioms DG.I1.projected_S_entropy
#print axioms DG.I1.swap_eq_or_adj
#print axioms DG.I1.connected
#print axioms DG.I1.pairs_card
#print axioms DG.I1.projected_S_adj
#print axioms DG.I1.projected_S_le
