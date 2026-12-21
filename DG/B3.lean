import DG.B1
import DG.B2
import Mathlib.Data.Finset.Powerset

noncomputable section
open scoped BigOperators
namespace DG.B3
open DG
variable {D : ℕ} {B : Margins D}
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable

def decreasing (x y : Ω B) : Finset (Fin B.I × Fin B.J) :=
  Finset.univ.filter fun e => cell y e.1 e.2 < cell x e.1 e.2

theorem decreasing_subset (x y : Ω B) : decreasing x y ⊆ B2.posCells x := by
  intro e he
  simp only [decreasing, Finset.mem_filter, Finset.mem_univ, true_and] at he
  exact B2.mem_posCells.mpr (Nat.zero_lt_of_lt he)

theorem card_decreasing {x y : Ω B} (h : Adj x y) : (decreasing x y).card = 2 := by
  obtain ⟨a,s,hs⟩ := h
  exact B1.step_card_decreasing hs

theorem eq_of_decreasing_eq {x y z : Ω B} (hy : Adj x y) (hz : Adj x z)
    (h : decreasing x y = decreasing x z) : y = z := by
  obtain ⟨a,s,ha⟩ := hy
  obtain ⟨b,t,hb⟩ := hz
  obtain ⟨rfl,rfl⟩ := B1.step_unique_of_decreasing ha hb h
  apply Subtype.ext
  funext i j
  apply Fin.ext
  have h1 := ha.2 i j
  have h2 := hb.2 i j
  change cell y i j = cell z i j
  omega

theorem degree_le_pos_choose (x : Ω B) : degree x ≤ (B2.posCells x).card.choose 2 := by
  rw [← Finset.card_powersetCard]
  apply Finset.card_le_card_of_injOn (decreasing x)
  · intro y hy
    exact Finset.mem_powersetCard.mpr
      ⟨decreasing_subset x y, card_decreasing (Finset.mem_filter.mp hy).2⟩
  · intro y hy z hz he
    exact eq_of_decreasing_eq (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2 he

theorem degree_le (x : Ω B) : degree x ≤ B.N.choose 2 :=
  (degree_le_pos_choose x).trans (Nat.choose_le_choose 2 (B2.posCells_card_le x))

theorem two_degree_le (x : Ω B) : 2 * degree x ≤ B.N ^ 2 := by
  calc
    2 * degree x ≤ 2 * B.N.choose 2 := Nat.mul_le_mul_left _ (degree_le x)
    _ = B.N * (B.N - 1) := B2.two_mul_choose_two _
    _ ≤ B.N * B.N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = B.N ^ 2 := by ring

theorem KF_diag (x : Ω B) (F : ℝ) : KF B F x x = 1 - (degree x : ℝ) / F := by
  simp [KF]

theorem KF_adj {x y : Ω B} (h : Adj x y) (F : ℝ) : KF B F x y = 1 / F := by
  simp [KF, B1.ne_of_adj h, h]

theorem KF_symm (F : ℝ) (x y : Ω B) : KF B F x y = KF B F y x := by
  by_cases h : x = y
  · subst y; rfl
  · simp [KF, h, Ne.symm h, B1.adj_comm]

theorem KF_split (F : ℝ) (x y : Ω B) :
    KF B F x y = (if x = y then 1 - (degree x : ℝ) / F else 0) +
      (if Adj x y then 1 / F else 0) := by
  by_cases h : x = y
  · subst y; simp [KF, B1.adj_irrefl]
  · simp [KF, h]

theorem KF_row_sum (F : ℝ) (x : Ω B) : ∑ y, KF B F x y = 1 := by
  simp_rw [KF_split]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.sum_filter]
  simp [degree, div_eq_mul_inv]

theorem KF_lazy (x : Ω B) {F : ℝ} (hF : 0 < F) (hN : n B ^ 2 ≤ F) :
    1 / 2 ≤ KF B F x x := by
  have hd : 2 * (degree x : ℝ) ≤ n B ^ 2 := by
    unfold n
    exact_mod_cast two_degree_le x
  rw [KF_diag]
  have : (degree x : ℝ) / F ≤ 1 / 2 := (div_le_iff₀ hF).mpr (by linarith)
  linarith

theorem KF_markov {F : ℝ} (hF : 0 < F) (hN : n B ^ 2 ≤ F) :
    IsMarkov (KF B F) := by
  intro x
  refine ⟨fun y => ?_, KF_row_sum F x⟩
  by_cases h : x = y
  · subst y; linarith [KF_lazy x hF hN]
  · simp only [KF, h, if_false]
    split_ifs <;> positivity

theorem kernel_mix {F : ℝ} (hF : F ≠ 0) (hN : B.N ≠ 0) (x y : Ω B) :
    KF B F x y = (1 - p B F) * (if x = y then 1 else 0) + p B F * Q B x y := by
  have hn : n B ≠ 0 := by
    unfold n
    exact_mod_cast hN
  unfold p Q
  unfold KF
  by_cases h : x = y <;> simp only [h, if_true, if_false]
  · field_simp
    ring
  · split_ifs <;> field_simp

theorem delta_row_sum (a : Rectangle B) (s : Bool) (i : Fin B.I) :
    ∑ j, delta a s i j = 0 := by
  by_cases hi : i = a.i
  · subst i
    simp [delta, a.hi.ne, Finset.mul_sum, Finset.sum_sub_distrib]
  · by_cases hi' : i = a.i'
    · subst i
      simp [delta, a.hi.ne', Finset.mul_sum, Finset.sum_sub_distrib]
    · simp [delta, hi, hi']

theorem delta_col_sum (a : Rectangle B) (s : Bool) (j : Fin B.J) :
    ∑ i, delta a s i j = 0 := by
  by_cases hj : j = a.j
  · subst j
    simp [delta, a.hj.ne, Finset.mul_sum, Finset.sum_sub_distrib]
  · by_cases hj' : j = a.j'
    · subst j
      simp [delta, a.hj.ne', Finset.mul_sum, Finset.sum_sub_distrib]
    · simp [delta, hj, hj']

theorem exists_step {x : Ω B} {a : Rectangle B} {s : Bool} (h : Legal x a s) :
    ∃ y : Ω B, B1.Step x y a s := by
  let z : Fin B.I → Fin B.J → ℕ := fun i j =>
    ((cell x i j : ℤ) + delta a s i j).toNat
  have hz (i : Fin B.I) (j : Fin B.J) :
      (z i j : ℤ) = (cell x i j : ℤ) + delta a s i j :=
    Int.toNat_of_nonneg (h i j)
  have hv : Valid B z := by
    constructor
    · intro i
      have he : (∑ j, (z i j : ℤ)) = B.r i := by
        simp_rw [hz]
        rw [Finset.sum_add_distrib, delta_row_sum, add_zero]
        exact_mod_cast x.property.1 i
      exact_mod_cast he
    · intro j
      have he : (∑ i, (z i j : ℤ)) = B.c j := by
        simp_rw [hz]
        rw [Finset.sum_add_distrib, delta_col_sum, add_zero]
        exact_mod_cast x.property.2 j
      exact_mod_cast he
  exact ⟨(naturalEquiv B).symm ⟨z,hv⟩, h, hz⟩

theorem step_target_unique {x y z : Ω B} {a : Rectangle B} {s : Bool}
    (hy : B1.Step x y a s) (hz : B1.Step x z a s) : y = z := by
  apply Subtype.ext
  funext i j
  apply Fin.ext
  change cell y i j = cell z i j
  have h1 := hy.2 i j
  have h2 := hz.2 i j
  omega

theorem existsUnique_step {x : Ω B} {a : Rectangle B} {s : Bool} (h : Legal x a s) :
    ∃! y : Ω B, B1.Step x y a s := by
  obtain ⟨y,hy⟩ := exists_step h
  exact ⟨y,hy,fun z hz => step_target_unique hz hy⟩


theorem legal_of_decSet_pos {x : Ω B} {a : Rectangle B} {s : Bool}
    (h : ∀ e ∈ B1.decSet a s, 0 < cell x e.1 e.2) : Legal x a s := by
  intro i j
  by_cases hd : delta a s i j < 0
  · have hm := (B1.delta_neg_iff a s (i,j)).mp hd
    have hp := h (i,j) hm
    have he := (B1.delta_eq_neg_one_iff a s (i,j)).mpr hm
    dsimp at he hp
    omega
  · have hn : (0 : ℤ) ≤ cell x i j := Int.natCast_nonneg _
    omega

theorem rectangle_of_pair (e f : Fin B.I × Fin B.J)
    (hi : e.1 ≠ f.1) (hj : e.2 ≠ f.2) :
    ∃ a : Rectangle B, ∃ s : Bool, B1.decSet a s = {e,f} := by
  rcases lt_or_gt_of_ne hi with hi | hi <;>
    rcases lt_or_gt_of_ne hj with hj | hj
  · exact ⟨⟨e.1,f.1,e.2,f.2,hi,hj⟩,false,by simp [B1.decSet]⟩
  · exact ⟨⟨e.1,f.1,f.2,e.2,hi,hj⟩,true,by simp [B1.decSet]⟩
  · refine ⟨⟨f.1,e.1,e.2,f.2,hi,hj⟩,true,?_⟩
    simp [B1.decSet, Finset.pair_comm]
  · refine ⟨⟨f.1,e.1,f.2,e.2,hi,hj⟩,false,?_⟩
    simp [B1.decSet, Finset.pair_comm]

theorem exists_adj_of_positive_pair (x : Ω B) (e f : Fin B.I × Fin B.J)
    (hi : e.1 ≠ f.1) (hj : e.2 ≠ f.2)
    (he : 0 < cell x e.1 e.2) (hf : 0 < cell x f.1 f.2) :
    ∃ y : Ω B, Adj x y ∧ decreasing x y = {e,f} := by
  obtain ⟨a,s,hs⟩ := rectangle_of_pair e f hi hj
  have hl : Legal x a s := legal_of_decSet_pos (by
    intro g hg
    rw [hs] at hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact he
    · exact hf)
  obtain ⟨y,hy⟩ := exists_step hl
  exact ⟨y, ⟨a,s,hy⟩, (B1.step_decreasing hy).trans hs⟩


def decreasingNeighbors (x : Ω B) (e : Fin B.I × Fin B.J) : Finset (Ω B) :=
  Finset.univ.filter fun y => Adj x y ∧ e ∈ decreasing x y

theorem decreasingNeighbors_card_le (x : Ω B) (e : Fin B.I × Fin B.J) :
    (decreasingNeighbors x e).card ≤ B.N := by
  have hc : (decreasingNeighbors x e).card ≤ (B2.posCells x).card := by
    rw [← Nat.choose_one_right (B2.posCells x).card, ← Finset.card_powersetCard]
    apply Finset.card_le_card_of_injOn (fun y => (decreasing x y).erase e)
    · intro y hy
      obtain ⟨ha,he⟩ := (Finset.mem_filter.mp hy).2
      apply Finset.mem_powersetCard.mpr
      refine ⟨(Finset.erase_subset _ _).trans (decreasing_subset x y), ?_⟩
      rw [Finset.card_erase_of_mem he, card_decreasing ha]
    · intro y hy z hz h
      obtain ⟨ha,he⟩ := (Finset.mem_filter.mp hy).2
      obtain ⟨hb,hf⟩ := (Finset.mem_filter.mp hz).2
      apply eq_of_decreasing_eq ha hb
      have hh := congrArg (fun t : Finset (Fin B.I × Fin B.J) => insert e t) h
      simpa [Finset.insert_erase he, Finset.insert_erase hf] using hh
  exact hc.trans (B2.posCells_card_le x)

def doubleDecreasingNeighbors (x : Ω B) (e f : Fin B.I × Fin B.J) : Finset (Ω B) :=
  (decreasingNeighbors x e).filter fun y => f ∈ decreasing x y

theorem decreasing_eq_pair {x y : Ω B} (ha : Adj x y)
    {e f : Fin B.I × Fin B.J} (hef : e ≠ f)
    (he : e ∈ decreasing x y) (hf : f ∈ decreasing x y) :
    decreasing x y = {e,f} := by
  apply Finset.eq_of_subset_of_card_le
  · intro g hg
    -- Compare the two-element subset with the full decreasing set.
    have hsub : ({e,f} : Finset _) ⊆ decreasing x y := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact he
      · exact hf
    have heq : ({e,f} : Finset _) = decreasing x y :=
      Finset.eq_of_subset_of_card_le hsub (by rw [card_decreasing ha]; simp [hef])
    simpa [heq] using hg
  · rw [card_decreasing ha]
    simp [hef]

theorem doubleDecreasingNeighbors_card_le (x : Ω B) (e f : Fin B.I × Fin B.J)
    (hef : e ≠ f) : (doubleDecreasingNeighbors x e f).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro y hy z hz
  obtain ⟨hy,hfy⟩ := Finset.mem_filter.mp hy
  obtain ⟨hz,hfz⟩ := Finset.mem_filter.mp hz
  obtain ⟨hay,hey⟩ := (Finset.mem_filter.mp hy).2
  obtain ⟨haz,hez⟩ := (Finset.mem_filter.mp hz).2
  apply eq_of_decreasing_eq hay haz
  rw [decreasing_eq_pair hay hef hey hfy, decreasing_eq_pair haz hef hez hfz]


theorem sum_KF_of_adj (x : Ω B) (F : ℝ) (A : Finset (Ω B))
    (hA : ∀ y ∈ A, Adj x y) :
    ∑ y ∈ A, KF B F x y = (A.card : ℝ) / F := by
  have h (y : Ω B) (hy : y ∈ A) := KF_adj (hA y hy) F
  rw [Finset.sum_congr rfl h]
  simp [div_eq_mul_inv]

theorem single_decrease_rate (x : Ω B) (e : Fin B.I × Fin B.J)
    {F : ℝ} (hF : 0 < F) :
    ∑ y ∈ decreasingNeighbors x e, KF B F x y ≤ q B F := by
  rw [sum_KF_of_adj x F _ (fun y hy => (Finset.mem_filter.mp hy).2.1)]
  unfold q n
  apply div_le_div_of_nonneg_right _ (le_of_lt hF)
  exact_mod_cast decreasingNeighbors_card_le x e

theorem double_decrease_rate (x : Ω B) (e f : Fin B.I × Fin B.J)
    (hef : e ≠ f) {F : ℝ} (hF : 0 < F) :
    ∑ y ∈ doubleDecreasingNeighbors x e f, KF B F x y ≤ 1 / F := by
  rw [sum_KF_of_adj x F _ (fun y hy =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.1)]
  apply div_le_div_of_nonneg_right _ (le_of_lt hF)
  exact_mod_cast doubleDecreasingNeighbors_card_le x e f hef


theorem filter_adj_sum (x : Ω B) (F : ℝ) (A : Ω B → Prop) (hx : ¬ A x) :
    (∑ y, if A y then KF B F x y else 0) =
      ∑ y ∈ Finset.univ.filter (fun y => Adj x y ∧ A y), KF B F x y := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  by_cases ha : A y
  · have hn : x ≠ y := by rintro rfl; exact hx ha
    by_cases had : Adj x y <;> simp [ha, had, KF, hn]
  · simp [ha]

theorem single_decrease_probability (x : Ω B) (e : Fin B.I × Fin B.J)
    {F : ℝ} (hF : 0 < F) :
    (∑ y, if cell y e.1 e.2 < cell x e.1 e.2 then KF B F x y else 0) ≤ q B F := by
  calc
    _ = ∑ y ∈ decreasingNeighbors x e, KF B F x y := by
      rw [decreasingNeighbors, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hd : cell y e.1 e.2 < cell x e.1 e.2
      · have hn : x ≠ y := by rintro rfl; omega
        by_cases ha : Adj x y <;> simp [decreasing, hd, ha, KF, hn]
      · simp [decreasing, hd]
    _ ≤ _ := single_decrease_rate x e hF

theorem double_decrease_probability (x : Ω B) (e f : Fin B.I × Fin B.J)
    (hef : e ≠ f) {F : ℝ} (hF : 0 < F) :
    (∑ y, if cell y e.1 e.2 < cell x e.1 e.2 ∧
        cell y f.1 f.2 < cell x f.1 f.2 then KF B F x y else 0) ≤ 1 / F := by
  calc
    _ = ∑ y ∈ doubleDecreasingNeighbors x e f, KF B F x y := by
      rw [doubleDecreasingNeighbors, decreasingNeighbors, Finset.filter_filter,
        Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      by_cases he : cell y e.1 e.2 < cell x e.1 e.2
      · have hn : x ≠ y := by rintro rfl; omega
        by_cases hf : cell y f.1 f.2 < cell x f.1 f.2
        · by_cases ha : Adj x y <;> simp [decreasing, he, hf, ha, KF, hn]
        · simp [decreasing, hf]
      · simp [decreasing, he]
    _ ≤ _ := double_decrease_rate x e f hef hF

theorem decSet_pair_separated (a : Rectangle B) (s : Bool) :
    ∃ e f : Fin B.I × Fin B.J,
      B1.decSet a s = {e,f} ∧ e.1 ≠ f.1 ∧ e.2 ≠ f.2 := by
  cases s
  · exact ⟨(a.i,a.j),(a.i',a.j'),rfl,a.hi.ne,a.hj.ne⟩
  · exact ⟨(a.i,a.j'),(a.i',a.j),rfl,a.hi.ne,a.hj.ne'⟩

theorem adj_positive_pair {x y : Ω B} (h : Adj x y) :
    ∃ e f : Fin B.I × Fin B.J, decreasing x y = {e,f} ∧
      e.1 ≠ f.1 ∧ e.2 ≠ f.2 ∧ 0 < cell x e.1 e.2 ∧ 0 < cell x f.1 f.2 := by
  obtain ⟨a,s,hs⟩ := h
  obtain ⟨e,f,hpair,hi,hj⟩ := decSet_pair_separated a s
  refine ⟨e,f,(B1.step_decreasing hs).trans hpair,hi,hj,?_,?_⟩
  · exact B1.decSet_pos hs.1 (by rw [hpair]; simp)
  · exact B1.decSet_pos hs.1 (by rw [hpair]; simp)

end DG.B3
