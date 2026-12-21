import DG.B3

noncomputable section
open scoped BigOperators
namespace DG.G1
open DG
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable
variable {D : ℕ} {B : Margins D}

def repeatedCells (x : Ω B) : Finset (Fin B.I × Fin B.J) :=
  Finset.univ.filter fun e => 2 ≤ cell x e.1 e.2

theorem T_eq_sum (x : Ω B) :
    T x = ∑ e : Fin B.I × Fin B.J, (cell x e.1 e.2 - 1) := by
  have h : (∑ e : Fin B.I × Fin B.J, (cell x e.1 e.2 - 1)) +
      (B2.posCells x).card = B.N := by
    rw [B2.posCells, Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib,
      ← B2.cell_sum x]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> omega
  change B.N - (B2.posCells x).card = _
  omega

theorem T_le_D_mul_repeated (x : Ω B) : T x ≤ D * (repeatedCells x).card := by
  rw [T_eq_sum, repeatedCells, Finset.card_eq_sum_ones, Finset.sum_filter,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  have h := cell_le x e.1 e.2
  split_ifs <;> simp_all <;> omega

def rowSupport (x : Ω B) (i : Fin B.I) : Finset (Fin B.J) :=
  Finset.univ.filter fun j => 0 < cell x i j

def colSupport (x : Ω B) (j : Fin B.J) : Finset (Fin B.I) :=
  Finset.univ.filter fun i => 0 < cell x i j

theorem rowSupport_card_le (x : Ω B) (i : Fin B.I) : (rowSupport x i).card ≤ D := by
  calc
    _ = ∑ j, if 0 < cell x i j then 1 else 0 := by
      rw [rowSupport, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ ≤ ∑ j, cell x i j := Finset.sum_le_sum (fun j _ => by split_ifs <;> omega)
    _ = B.r i := x.property.1 i
    _ ≤ D := B.r_le i

theorem colSupport_card_le (x : Ω B) (j : Fin B.J) : (colSupport x j).card ≤ D := by
  calc
    _ = ∑ i, if 0 < cell x i j then 1 else 0 := by
      rw [colSupport, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ ≤ ∑ i, cell x i j := Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
    _ = B.c j := x.property.2 j
    _ ≤ D := B.c_le j

def exceptionalPartners (x : Ω B) (e : Fin B.I × Fin B.J) :
    Finset (Fin B.I × Fin B.J) :=
  (B2.posCells x).filter fun f => 0 < cell x f.1 e.2 ∨ 0 < cell x e.1 f.2

theorem exceptionalPartners_card_le (x : Ω B) (e : Fin B.I × Fin B.J) :
    (exceptionalPartners x e).card ≤ 2 * D ^ 2 := by
  let A := (colSupport x e.2).biUnion fun i =>
    (rowSupport x i).image fun j => (i,j)
  let C := (rowSupport x e.1).biUnion fun j =>
    (colSupport x j).image fun i => (i,j)
  have hA : A.card ≤ D * D := by
    calc
      _ ≤ ∑ i ∈ colSupport x e.2, ((rowSupport x i).image fun j => (i,j)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ colSupport x e.2, D := Finset.sum_le_sum fun i _ =>
        (Finset.card_image_le).trans (rowSupport_card_le x i)
      _ ≤ D * D := by simpa using Nat.mul_le_mul_right D (colSupport_card_le x e.2)
  have hC : C.card ≤ D * D := by
    calc
      _ ≤ ∑ j ∈ rowSupport x e.1, ((colSupport x j).image fun i => (i,j)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ rowSupport x e.1, D := Finset.sum_le_sum fun j _ =>
        (Finset.card_image_le).trans (colSupport_card_le x j)
      _ ≤ D * D := by simpa using Nat.mul_le_mul_right D (rowSupport_card_le x e.1)
  have hs : exceptionalPartners x e ⊆ A ∪ C := by
    intro f hf
    obtain ⟨hf, hh⟩ := Finset.mem_filter.mp hf
    have hp := B2.mem_posCells.mp hf
    rcases hh with hh | hh
    · apply Finset.mem_union_left
      apply Finset.mem_biUnion.mpr
      exact ⟨f.1, by simpa [colSupport] using hh,
        Finset.mem_image.mpr ⟨f.2, by simpa [rowSupport] using hp, rfl⟩⟩
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      exact ⟨f.2, by simpa [rowSupport] using hh,
        Finset.mem_image.mpr ⟨f.1, by simpa [colSupport] using hp, rfl⟩⟩
  have := (Finset.card_le_card hs).trans (Finset.card_union_le A C)
  nlinarith

def exceptionalPairs (x : Ω B) :=
  (B2.posCells x).sigma fun e => exceptionalPartners x e

theorem exceptionalPairs_card_le (x : Ω B) :
    (exceptionalPairs x).card ≤ 2 * D ^ 2 * B.N := by
  rw [exceptionalPairs, Finset.card_sigma]
  calc
    _ ≤ ∑ _e ∈ B2.posCells x, 2 * D ^ 2 :=
      Finset.sum_le_sum fun e _ => exceptionalPartners_card_le x e
    _ = 2 * D ^ 2 * (B2.posCells x).card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (B2.posCells_card_le x)

theorem T_le_T_add_two {x y : Ω B} (h : Adj x y) : T y ≤ T x + 2 := by
  have hs : B2.posCells x \ B2.posCells y ⊆ B3.decreasing x y := by
    intro e he
    obtain ⟨hx,hy⟩ := Finset.mem_sdiff.mp he
    have hx := B2.mem_posCells.mp hx
    have hy : cell y e.1 e.2 = 0 := by
      have := mt B2.mem_posCells.mpr hy
      omega
    simp [B3.decreasing, hy, hx]
  have hc := Finset.card_le_card hs
  rw [B3.card_decreasing h] at hc
  have hd := Finset.card_le_card_sdiff_add_card (s := B2.posCells x) (t := B2.posCells y)
  have hx := B2.posCells_card_le x
  have hy := B2.posCells_card_le y
  change B.N - (B2.posCells y).card ≤ B.N - (B2.posCells x).card + 2
  omega

theorem abs_T_sub_le_two {x y : Ω B} (h : Adj x y) :
    |(T y : ℤ) - T x| ≤ 2 := by
  have h1 := T_le_T_add_two h
  have h2 := T_le_T_add_two (B1.adj_symm h)
  rw [abs_le]
  constructor <;> omega

theorem Q_nonneg (hN : 0 < B.N) (x y : Ω B) : 0 ≤ Q B x y := by
  have hn : 0 < n B := by unfold n; exact_mod_cast hN
  exact (B3.KF_markov (by positivity : 0 < n B ^ 2) le_rfl x).1 y

theorem Q_cut_flow (A : Finset (Ω B)) :
    (∑ x ∈ A, ∑ y ∈ Aᶜ, π x * Q B x y) =
      ∑ y ∈ Aᶜ, ∑ x ∈ A, π y * Q B y x := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  rw [Q, B3.KF_symm]
  rfl

theorem Q_inflow_levels {x y : Ω B} {j : ℕ}
    (hx : T x < j) (hy : j ≤ T y) (hQ : Q B x y ≠ 0) :
    T x + 1 = j ∨ T x + 2 = j := by
  have hne : x ≠ y := by rintro rfl; omega
  have ha : Adj x y := by
    by_contra ha
    exact hQ (by simp [Q, KF, hne, ha])
  have := T_le_T_add_two ha
  omega

theorem delta_bounds (a : Rectangle B) (s : Bool) (e : Fin B.I × Fin B.J) :
    -1 ≤ delta a s e.1 e.2 ∧ delta a s e.1 e.2 ≤ 1 := by
  unfold delta
  split_ifs <;> norm_num

theorem step_T_change {x y : Ω B} {a : Rectangle B} {s : Bool}
    (h : B1.Step x y a s) :
    (T y : ℤ) - T x =
      (((B1.decSet a s).filter fun e => cell x e.1 e.2 = 1).card : ℤ) -
      (((B1.decSet a (!s)).filter fun e => cell x e.1 e.2 = 0).card : ℤ) := by
  have hi (e : Fin B.I × Fin B.J) :
      (if 0 < cell x e.1 e.2 then (1 : ℤ) else 0) -
      (if 0 < cell y e.1 e.2 then (1 : ℤ) else 0) =
      (if e ∈ B1.decSet a s ∧ cell x e.1 e.2 = 1 then (1 : ℤ) else 0) -
      (if e ∈ B1.decSet a (!s) ∧ cell x e.1 e.2 = 0 then (1 : ℤ) else 0) := by
    have he := h.2 e.1 e.2
    have hb := delta_bounds a s e
    have hm := B1.delta_eq_neg_one_iff a s e
    have hp := B1.delta_eq_neg_one_iff a (!s) e
    rw [B1.delta_not] at hp
    simp only [← hm, ← hp]
    split_ifs <;> omega
  have hh := congrArg (fun f : (Fin B.I × Fin B.J) → ℤ => ∑ e, f e) (funext hi)
  simp only [Finset.sum_sub_distrib] at hh
  have hc (A : Finset (Fin B.I × Fin B.J)) :
      (∑ e : Fin B.I × Fin B.J, if e ∈ A then (1 : ℤ) else 0) = A.card := by
    simp
  have hleft (z : Ω B) :
      (∑ e : Fin B.I × Fin B.J, if 0 < cell z e.1 e.2 then (1 : ℤ) else 0) =
        (B2.posCells z).card := by
    simpa only [B2.posCells, Finset.mem_filter, Finset.mem_univ, true_and] using
      hc (B2.posCells z)
  rw [hleft x, hleft y] at hh
  have hright (t : Bool) (v : ℕ) :
      (∑ e : Fin B.I × Fin B.J,
        if e ∈ B1.decSet a t ∧ cell x e.1 e.2 = v then (1 : ℤ) else 0) =
        (((B1.decSet a t).filter fun e => cell x e.1 e.2 = v).card : ℤ) := by
    simpa only [Finset.mem_filter] using hc ((B1.decSet a t).filter fun e => cell x e.1 e.2 = v)
  rw [hright s 1, hright (!s) 0] at hh
  have hx := B2.posCells_card_le x
  have hy := B2.posCells_card_le y
  change ((B.N - (B2.posCells y).card : ℕ) : ℤ) -
    ((B.N - (B2.posCells x).card : ℕ) : ℤ) = _
  omega

theorem rectangle_of_pair_cross (e f : Fin B.I × Fin B.J)
    (hi : e.1 ≠ f.1) (hj : e.2 ≠ f.2) :
    ∃ a : Rectangle B, ∃ s : Bool,
      B1.decSet a s = {e,f} ∧ B1.decSet a (!s) = {(e.1,f.2),(f.1,e.2)} := by
  rcases lt_or_gt_of_ne hi with hi | hi <;>
    rcases lt_or_gt_of_ne hj with hj | hj
  · exact ⟨⟨e.1,f.1,e.2,f.2,hi,hj⟩,false,by simp [B1.decSet]⟩
  · exact ⟨⟨e.1,f.1,f.2,e.2,hi,hj⟩,true,by simp [B1.decSet]⟩
  · exact ⟨⟨f.1,e.1,e.2,f.2,hi,hj⟩,true,by simp [B1.decSet, Finset.pair_comm]⟩
  · exact ⟨⟨f.1,e.1,f.2,e.2,hi,hj⟩,false,by simp [B1.decSet, Finset.pair_comm]⟩

theorem T_change_of_pair {x y : Ω B} (ha : Adj x y)
    {e f : Fin B.I × Fin B.J} (hi : e.1 ≠ f.1) (hj : e.2 ≠ f.2)
    (hd : B3.decreasing x y = {e,f}) :
    (T y : ℤ) - T x =
      (({e,f} : Finset _).filter fun g => cell x g.1 g.2 = 1).card -
      ((({(e.1,f.2),(f.1,e.2)} : Finset _).filter fun g => cell x g.1 g.2 = 0).card : ℤ) := by
  obtain ⟨a,s,he,hf⟩ := rectangle_of_pair_cross e f hi hj
  obtain ⟨b,t,ht⟩ := ha
  have hb : B1.decSet b t = B1.decSet a s := (B1.step_decreasing ht).symm.trans (hd.trans he.symm)
  obtain ⟨rfl,rfl⟩ := B1.eq_of_decSet_eq hb
  simpa only [he,hf] using step_T_change ht

theorem T_nonincrease_of_nonexceptional {x y : Ω B} (ha : Adj x y)
    {e f : Fin B.I × Fin B.J} (hi : e.1 ≠ f.1) (hj : e.2 ≠ f.2)
    (hd : B3.decreasing x y = {e,f})
    (hzero : cell x e.1 f.2 = 0 ∧ cell x f.1 e.2 = 0) : T y ≤ T x := by
  have h := T_change_of_pair ha hi hj hd
  have hc : (({(e.1,f.2),(f.1,e.2)} : Finset _).filter
      fun g => cell x g.1 g.2 = 0).card = 2 := by
    simp [Finset.filter_insert, Finset.filter_singleton, hzero.1, hzero.2, hi]
  have hl : (({e,f} : Finset _).filter fun g => cell x g.1 g.2 = 1).card ≤ 2 := by
    exact (Finset.card_filter_le _ _).trans (by have hef : e ≠ f := fun h => hi (congrArg Prod.fst h); simp [hef])
  rw [hc] at h
  omega

theorem exists_down_of_nonexceptional (x : Ω B) (e f : Fin B.I × Fin B.J)
    (he : 2 ≤ cell x e.1 e.2) (hf : 0 < cell x f.1 f.2)
    (hn : f ∉ exceptionalPartners x e) :
    ∃ y : Ω B, Adj x y ∧ B3.decreasing x y = {e,f} ∧ T y < T x := by
  have hz : cell x e.1 f.2 = 0 ∧ cell x f.1 e.2 = 0 := by
    simp only [exceptionalPartners, Finset.mem_filter, B2.mem_posCells] at hn
    omega
  have hi : e.1 ≠ f.1 := by intro h; rw [← h] at hz; omega
  have hj : e.2 ≠ f.2 := by intro h; rw [← h] at hz; omega
  obtain ⟨y,ha,hd⟩ := B3.exists_adj_of_positive_pair x e f hi hj (by omega) hf
  refine ⟨y,ha,hd,?_⟩
  have h := T_change_of_pair ha hi hj hd
  have hc : (({(e.1,f.2),(f.1,e.2)} : Finset _).filter
      fun g => cell x g.1 g.2 = 0).card = 2 := by
    simp [Finset.filter_insert, Finset.filter_singleton, hz.1, hz.2, hi]
  have hl : (({e,f} : Finset _).filter fun g => cell x g.1 g.2 = 1).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro g hg k hk
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hg hk
    rcases hg.1 with rfl | rfl <;> rcases hk.1 with rfl | rfl <;> first | omega | rfl
  rw [hc] at h
  omega

def upNeighbors (x : Ω B) : Finset (Ω B) :=
  Finset.univ.filter fun y => Adj x y ∧ T x < T y

def downNeighbors (x : Ω B) : Finset (Ω B) :=
  Finset.univ.filter fun y => Adj x y ∧ T y < T x

theorem up_pair {x y : Ω B} (hy : y ∈ upNeighbors x) :
    ∃ e f : Fin B.I × Fin B.J,
      e ∈ B2.posCells x ∧ f ∈ exceptionalPartners x e ∧ B3.decreasing x y = {e,f} := by
  obtain ⟨ha,ht⟩ := (Finset.mem_filter.mp hy).2
  obtain ⟨e,f,hd,hi,hj,he,hf⟩ := B3.adj_positive_pair ha
  refine ⟨e,f,B2.mem_posCells.mpr he,?_,hd⟩
  by_contra hn
  have hz : cell x e.1 f.2 = 0 ∧ cell x f.1 e.2 = 0 := by
    simp only [exceptionalPartners, Finset.mem_filter, B2.mem_posCells] at hn
    omega
  have := T_nonincrease_of_nonexceptional ha hi hj hd hz
  omega

theorem upNeighbors_card_le (x : Ω B) : (upNeighbors x).card ≤ 2 * D ^ 2 * B.N := by
  classical
  choose e f he hf hd using fun y : ↥(upNeighbors x) => up_pair y.property
  let F : ↥(upNeighbors x) → ↥(exceptionalPairs x) := fun y =>
    ⟨⟨e y, f y⟩, Finset.mem_sigma.mpr ⟨he y, hf y⟩⟩
  have hinj : Function.Injective F := by
    intro y z h
    have hval := congrArg Subtype.val h
    have heq : e y = e z := congrArg Sigma.fst hval
    have hfq : f y = f z := by
      have := congrArg (fun p : (g : Fin B.I × Fin B.J) × (Fin B.I × Fin B.J) => p.2) hval
      exact this
    apply Subtype.ext
    apply B3.eq_of_decreasing_eq (Finset.mem_filter.mp y.property).2.1
      (Finset.mem_filter.mp z.property).2.1
    rw [hd y, hd z, heq, hfq]
  have hc : (upNeighbors x).card ≤ (exceptionalPairs x).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hinj
  exact hc.trans (exceptionalPairs_card_le x)

theorem Q_up_rate (x : Ω B) (hN : 0 < B.N) :
    (∑ y, if T x < T y then Q B x y else 0) ≤ 2 * (D : ℝ)^2 / n B := by
  have hn : 0 < n B := by unfold n; exact_mod_cast hN
  have hh : (∑ y, if T x < T y then Q B x y else 0) =
      ∑ y ∈ upNeighbors x, KF B (n B ^ 2) x y := by
    rw [upNeighbors, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases ht : T x < T y
    · have hne : x ≠ y := by rintro rfl; omega
      by_cases ha : Adj x y <;> simp [Q, KF, ht, hne, ha]
    · simp [ht]
  rw [hh]
  rw [B3.sum_KF_of_adj x _ _ (fun y hy => (Finset.mem_filter.mp hy).2.1)]
  apply (div_le_iff₀ (sq_pos_of_pos hn)).mpr
  have hc : ((upNeighbors x).card : ℝ) ≤ 2 * (D : ℝ)^2 * n B := by
    unfold n
    exact_mod_cast upNeighbors_card_le x
  calc
    _ ≤ 2 * (D : ℝ)^2 * n B := hc
    _ = 2 * (D : ℝ)^2 / n B * n B ^ 2 := by field_simp; ring

def goodPairs (x : Ω B) :=
  (repeatedCells x).sigma fun e => B2.posCells x \ exceptionalPartners x e

theorem goodPair_target (x : Ω B) (p : ↥(goodPairs x)) :
    ∃ y : Ω B, y ∈ downNeighbors x ∧ B3.decreasing x y = {p.val.1,p.val.2} := by
  obtain ⟨he,hf⟩ := Finset.mem_sigma.mp p.property
  obtain ⟨hf,hn⟩ := Finset.mem_sdiff.mp hf
  have he : 2 ≤ cell x p.val.1.1 p.val.1.2 := (Finset.mem_filter.mp he).2
  obtain ⟨y,ha,hd,ht⟩ := exists_down_of_nonexceptional x p.val.1 p.val.2 he
    (B2.mem_posCells.mp hf) hn
  exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,ht⟩,hd⟩

theorem goodPair_ne (x : Ω B) (p : ↥(goodPairs x)) : p.val.2 ≠ p.val.1 := by
  obtain ⟨he,hf⟩ := Finset.mem_sigma.mp p.property
  obtain ⟨hf,hn⟩ := Finset.mem_sdiff.mp hf
  have hp := B2.mem_posCells.mp hf
  intro heq
  apply hn
  apply Finset.mem_filter.mpr
  exact ⟨hf,Or.inl (by simpa [heq] using hp)⟩

theorem goodPairs_card_le (x : Ω B) : (goodPairs x).card ≤ 2 * (downNeighbors x).card := by
  classical
  choose g hg hd using goodPair_target x
  let A := (downNeighbors x).sigma fun y => B3.decreasing x y
  let F : ↥(goodPairs x) → ↥A := fun p =>
    ⟨⟨g p,p.val.1⟩,Finset.mem_sigma.mpr ⟨hg p, by rw [hd p]; simp⟩⟩
  have hinj : Function.Injective F := by
    intro p q h
    have hval := congrArg Subtype.val h
    have hy : g p = g q := congrArg Sigma.fst hval
    have he : p.val.1 = q.val.1 :=
      congrArg (fun v : (y : Ω B) × (Fin B.I × Fin B.J) => v.2) hval
    have hpair : ({p.val.1,p.val.2} : Finset _) = {q.val.1,q.val.2} := by
      rw [← hd p, ← hd q, hy]
    have hm : p.val.2 ∈ ({q.val.1,q.val.2} : Finset _) := hpair ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have hf : p.val.2 = q.val.2 := hm.resolve_left (by rw [← he]; exact goodPair_ne x p)
    apply Subtype.ext
    exact Sigma.ext he (heq_of_eq hf)
  have hc : (goodPairs x).card ≤ A.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hinj
  have ha : A.card = 2 * (downNeighbors x).card := by
    rw [Finset.card_sigma]
    calc
      _ = ∑ _y ∈ downNeighbors x, 2 := Finset.sum_congr rfl fun y hy =>
        B3.card_decreasing (Finset.mem_filter.mp hy).2.1
      _ = _ := by simp [mul_comm]
  exact hc.trans_eq ha

theorem goodPartners_lower (x : Ω B) (e : Fin B.I × Fin B.J)
    (hN : 4 * D ^ 3 ≤ B.N) :
    B.N ≤ 2 * D * (B2.posCells x \ exceptionalPartners x e).card := by
  have hs := B2.N_le_D_mul_posCells_card x
  have he := exceptionalPartners_card_le x e
  have hc := Finset.card_le_card_sdiff_add_card (s := B2.posCells x)
    (t := exceptionalPartners x e)
  have hm := Nat.mul_le_mul_left D (hc.trans (Nat.add_le_add_left he _))
  nlinarith

theorem downNeighbors_lower (x : Ω B) (hN : 4 * D ^ 3 ≤ B.N) :
    T x * B.N ≤ 4 * D ^ 2 * (downNeighbors x).card := by
  have hs : (repeatedCells x).card * B.N ≤ 2 * D * (goodPairs x).card := by
    rw [goodPairs, Finset.card_sigma, Finset.mul_sum]
    calc
      _ = ∑ _e ∈ repeatedCells x, B.N := by simp
      _ ≤ _ := Finset.sum_le_sum fun e _ => goodPartners_lower x e hN
  have ht := T_le_D_mul_repeated x
  have hmul := Nat.mul_le_mul_right B.N ht
  have hsum := Nat.mul_le_mul_left D hs
  have hc := Nat.mul_le_mul_left (2 * D ^ 2) (goodPairs_card_le x)
  nlinarith

theorem Q_down_rate (x : Ω B) (hD : 0 < D) (hN : 4 * D ^ 3 ≤ B.N) :
    (T x : ℝ) / (4 * (D : ℝ)^2 * n B) ≤
      ∑ y, if T y < T x then Q B x y else 0 := by
  have hnN : 0 < B.N := lt_of_lt_of_le (by positivity) hN
  have hn : 0 < n B := by unfold n; exact_mod_cast hnN
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hh : (∑ y, if T y < T x then Q B x y else 0) =
      ∑ y ∈ downNeighbors x, KF B (n B ^ 2) x y := by
    rw [downNeighbors, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases ht : T y < T x
    · have hne : x ≠ y := by rintro rfl; omega
      by_cases ha : Adj x y <;> simp [Q, KF, ht, hne, ha]
    · simp [ht]
  rw [hh]
  rw [B3.sum_KF_of_adj x _ _ (fun y hy => (Finset.mem_filter.mp hy).2.1)]
  apply (div_le_div_iff₀ (by positivity) (sq_pos_of_pos hn)).mpr
  have hc : (T x : ℝ) * n B ≤ 4 * (D : ℝ)^2 * (downNeighbors x).card := by
    unfold n
    exact_mod_cast downNeighbors_lower x hN
  nlinarith [mul_le_mul_of_nonneg_right hc hn.le]

def level (B : Margins D) (j : ℕ) : Finset (Ω B) :=
  Finset.univ.filter fun x => T x = j

def lowerBand (B : Margins D) (j : ℕ) : Finset (Ω B) :=
  Finset.univ.filter fun x => T x + 1 = j ∨ T x + 2 = j

def cutCount (B : Margins D) (j : ℕ) : ℕ :=
  ∑ x : Ω B, ∑ y : Ω B, if Adj x y ∧ j ≤ T x ∧ T y < j then 1 else 0

theorem down_count_le_cut (j : ℕ) :
    (∑ x ∈ level B j, (downNeighbors x).card) ≤ cutCount B j := by
  rw [level, Finset.sum_filter, cutCount]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : T x = j
  · simp only [hx, if_true]
    rw [downNeighbors, Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro y _
    by_cases ha : Adj x y <;> by_cases ht : T y < j <;> simp [hx, ha, ht]
  · simp [hx]

theorem cut_le_up_count (j : ℕ) :
    cutCount B j ≤ ∑ y ∈ lowerBand B j, (upNeighbors y).card := by
  rw [cutCount, Finset.sum_comm, lowerBand, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro y _
  by_cases hb : T y + 1 = j ∨ T y + 2 = j
  · simp only [hb, if_true]
    rw [upNeighbors, Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro x _
    by_cases h : Adj x y ∧ j ≤ T x ∧ T y < j
    · have hs := B1.adj_symm h.1
      have ht : T y < T x := by omega
      simp [h,hs,ht]
    · simp [h]
  · simp only [hb, if_false]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro x _
    have hn : ¬ (Adj x y ∧ j ≤ T x ∧ T y < j) := by
      rintro ⟨ha,hx,hy⟩
      have ht := T_le_T_add_two (B1.adj_symm ha)
      omega
    simp [hn]

theorem level_count_rec (j : ℕ) (hD : 0 < D) (hN : 4 * D ^ 3 ≤ B.N) :
    j * (level B j).card ≤ 8 * D ^ 4 * (lowerBand B j).card := by
  have hn : 0 < B.N := lt_of_lt_of_le (by positivity) hN
  have hl : (j * B.N) * (level B j).card ≤
      4 * D ^ 2 * ∑ x ∈ level B j, (downNeighbors x).card := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ _x ∈ level B j, j * B.N := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun x hx => by
        have hx : T x = j := (Finset.mem_filter.mp hx).2
        simpa [hx] using downNeighbors_lower x hN
  have hu : (∑ y ∈ lowerBand B j, (upNeighbors y).card) ≤
      (2 * D ^ 2 * B.N) * (lowerBand B j).card := by
    calc
      _ ≤ ∑ _y ∈ lowerBand B j, 2 * D ^ 2 * B.N :=
        Finset.sum_le_sum fun y _ => upNeighbors_card_le y
      _ = _ := by simp [mul_comm]
  have hc := (down_count_le_cut (B := B) j).trans (cut_le_up_count (B := B) j)
  have hh := Nat.mul_le_mul_left (4 * D ^ 2) (hc.trans hu)
  have hfinal : (j * (level B j).card) * B.N ≤
      (8 * D ^ 4 * (lowerBand B j).card) * B.N := by nlinarith
  exact Nat.le_of_mul_le_mul_right hfinal hn

theorem lowerBand_one : lowerBand B 1 = level B 0 := by
  ext x
  simp only [lowerBand, level, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

theorem lowerBand_add_two (j : ℕ) : lowerBand B (j + 2) = level B (j + 1) ∪ level B j := by
  ext x
  simp only [lowerBand, level, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  omega

theorem levels_disjoint {i j : ℕ} (h : i ≠ j) : Disjoint (level B i) (level B j) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hx := (Finset.mem_filter.mp hx).2
  have hy := (Finset.mem_filter.mp hy).2
  exact h (hx.symm.trans hy)

def levelMass (B : Margins D) (j : ℕ) : ℝ :=
  (level B j).card / Fintype.card (Ω B)

theorem levelMass_eq (j : ℕ) : levelMass B j = ∑ x ∈ level B j, π x := by
  simp [levelMass, π, div_eq_mul_inv]

theorem levelMass_nonneg (j : ℕ) : 0 ≤ levelMass B j := by
  unfold levelMass
  positivity

theorem levelMass_rec_one (hD : 0 < D) (hN : 4 * D ^ 3 ≤ B.N) :
    levelMass B 1 ≤ 8 * (D : ℝ)^4 * levelMass B 0 := by
  have h := level_count_rec (B := B) 1 hD hN
  rw [lowerBand_one, one_mul] at h
  have hr : ((level B 1).card : ℝ) ≤ 8 * (D : ℝ)^4 * (level B 0).card := by exact_mod_cast h
  unfold levelMass
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hr (by positivity)

theorem levelMass_rec_add_two (j : ℕ) (hD : 0 < D) (hN : 4 * D ^ 3 ≤ B.N) :
    ((j + 2 : ℕ) : ℝ) * levelMass B (j + 2) ≤
      8 * (D : ℝ)^4 * (levelMass B (j + 1) + levelMass B j) := by
  have h := level_count_rec (B := B) (j + 2) hD hN
  rw [lowerBand_add_two, Finset.card_union_of_disjoint (levels_disjoint (by omega))] at h
  have hr : ((j + 2 : ℕ) : ℝ) * (level B (j + 2)).card ≤
      8 * (D : ℝ)^4 * ((level B (j + 1)).card + (level B j).card) := by exact_mod_cast h
  unfold levelMass
  rw [← add_div, ← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hr (by positivity)

theorem levelMass_rec (j : ℕ) (hj : 1 ≤ j) (hD : 0 < D) (hN : 4 * D ^ 3 ≤ B.N) :
    (j : ℝ) * levelMass B j ≤ 8 * (D : ℝ)^4 *
      (levelMass B (j - 1) + if j = 1 then 0 else levelMass B (j - 2)) := by
  by_cases h : j = 1
  · subst j
    simpa using levelMass_rec_one (B := B) hD hN
  · obtain ⟨k,rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    simpa using levelMass_rec_add_two (B := B) k hD hN

theorem T_le_N (x : Ω B) : T x ≤ B.N := Nat.sub_le _ _

theorem levelMass_eq_zero {j : ℕ} (hj : B.N < j) : levelMass B j = 0 := by
  have he : level B j = ∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro x hx
    have hx : T x = j := (Finset.mem_filter.mp hx).2
    have := T_le_N x
    omega
  simp [levelMass, he]

theorem levelMass_sum [Nonempty (Ω B)] :
    ∑ j ∈ Finset.range (B.N + 1), levelMass B j = 1 := by
  simp_rw [levelMass_eq, level, Finset.sum_filter]
  rw [Finset.sum_comm]
  have h (x : Ω B) : (∑ j ∈ Finset.range (B.N + 1), if T x = j then π x else 0) = π x := by
    have hx : T x ∈ Finset.range (B.N + 1) := Finset.mem_range.mpr (by have := T_le_N x; omega)
    simp [hx]
  simp_rw [h]
  simp [π, Fintype.card_ne_zero]

theorem Q_abs_T_sub_le_two {x y : Ω B} (hQ : Q B x y ≠ 0) :
    |(T y : ℤ) - T x| ≤ 2 := by
  by_cases he : x = y
  · subst y; simp
  · have ha : Adj x y := by
      by_contra ha
      exact hQ (by simp [Q, KF, he, ha])
    exact abs_T_sub_le_two ha

theorem mem_exceptionalPartners_iff (x : Ω B) (e f : Fin B.I × Fin B.J)
    (he : 0 < cell x e.1 e.2) :
    f ∈ exceptionalPartners x e ↔ 0 < cell x f.1 f.2 ∧
      (e.1 = f.1 ∨ e.2 = f.2 ∨ 0 < cell x e.1 f.2 ∨ 0 < cell x f.1 e.2) := by
  simp only [exceptionalPartners, Finset.mem_filter, B2.mem_posCells]
  constructor
  · rintro ⟨hf,ha | hb⟩
    · exact ⟨hf,Or.inr (Or.inr (Or.inr ha))⟩
    · exact ⟨hf,Or.inr (Or.inr (Or.inl hb))⟩
  · rintro ⟨hf,ha | hb | hc | hd⟩
    · exact ⟨hf,Or.inl (by simpa [← ha] using he)⟩
    · exact ⟨hf,Or.inr (by simpa [← hb] using he)⟩
    · exact ⟨hf,Or.inr hc⟩
    · exact ⟨hf,Or.inl hd⟩

theorem T_change_indicators {x y : Ω B} (ha : Adj x y)
    {e f : Fin B.I × Fin B.J} (hi : e.1 ≠ f.1) (hj : e.2 ≠ f.2)
    (hd : B3.decreasing x y = {e,f}) :
    (T y : ℤ) - T x =
      (if cell x e.1 e.2 = 1 then 1 else 0) +
      (if cell x f.1 f.2 = 1 then 1 else 0) -
      (if cell x e.1 f.2 = 0 then 1 else 0) -
      (if cell x f.1 e.2 = 0 then 1 else 0) := by
  have hc (u v : Fin B.I × Fin B.J) (huv : u ≠ v) (k : ℕ) :
      ((({u,v} : Finset _).filter fun g => cell x g.1 g.2 = k).card : ℤ) =
        (if cell x u.1 u.2 = k then 1 else 0) + (if cell x v.1 v.2 = k then 1 else 0) := by
    by_cases hu : cell x u.1 u.2 = k <;> by_cases hv : cell x v.1 v.2 = k <;>
      simp [Finset.filter_insert, Finset.filter_singleton, hu, hv, huv]
  rw [T_change_of_pair ha hi hj hd,
    hc e f (fun h => hi (congrArg Prod.fst h)),
    hc (e.1,f.2) (f.1,e.2) (fun h => hi (Prod.mk.inj h).1)]
  ring

end DG.G1
