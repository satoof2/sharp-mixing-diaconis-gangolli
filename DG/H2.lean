import DG.H1
import DG.F2

noncomputable section
set_option linter.unusedSectionVars false
open scoped BigOperators
namespace DG.H2
open DG H1
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def known (o : Fin (Fintype.card α) ≃ α) (k : ℕ) : Finset α :=
  Finset.univ.filter (fun a => (o.symm a).val < k)

theorem known_zero (o : Fin (Fintype.card α) ≃ α) : known o 0 = ∅ := by
  simp [known]

theorem known_last (o : Fin (Fintype.card α) ≃ α) :
    known o (Fintype.card α) = Finset.univ := by
  ext a
  simp [known, (o.symm a).isLt]

theorem known_succ (o : Fin (Fintype.card α) ≃ α) (k : Fin (Fintype.card α)) :
    known o (k.val + 1) = insert (o k) (known o k.val) := by
  ext a
  simp only [known, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  have he : a = o k ↔ (o.symm a).val = k.val := by
    constructor
    · rintro rfl; simp
    · intro h
      have hh : o.symm a = k := Fin.ext h
      exact (o.symm_apply_eq).mp hh
  rw [he]
  omega

theorem next_not_known (o : Fin (Fintype.card α) ≃ α) (k : Fin (Fintype.card α)) :
    o k ∉ known o k.val := by
  simp [known]

def childMean (K : Finset α) (σ₀ : α ≃ β) (i : α) (g : (α ≃ β) → ℝ)
    (b : {b : β // Unused K σ₀ b}) : ℝ :=
  (∑ τ : Forced K σ₀ i b.val, g τ.val) / Fintype.card (Forced K σ₀ i b.val)

theorem childMean_eq_force (K : Finset α) (σ₀ : α ≃ β) (i : α) (hi : i ∉ K)
    (g : (α ≃ β) → ℝ) (b : {b : β // Unused K σ₀ b}) :
    childMean K σ₀ i g b =
      ∑ σ : Comp K σ₀, (1 / (Fintype.card (Comp K σ₀) : ℝ)) * g (force i b.val σ.val) := by
  rw [childMean, avg_force K σ₀ i b.val hi b.property g]
  rw [← Finset.mul_sum]
  ring

theorem Ent_childMean_le (K : Finset α) (σ₀ : α ≃ β) (i : α) (hi : i ∉ K)
    (g : (α ≃ β) → ℝ) (hg : ∀ σ, 0 ≤ g σ)
    (μ : {b : β // Unused K σ₀ b} → ℝ) (hμ : ∀ b, 0 ≤ μ b) :
    Ent μ (childMean K σ₀ i g) ≤
      ∑ σ : Comp K σ₀, (1 / (Fintype.card (Comp K σ₀) : ℝ)) *
        Ent μ (fun b => g (force i b.val σ.val)) := by
  have he : childMean K σ₀ i g = fun b =>
      ∑ σ : Comp K σ₀, (1 / (Fintype.card (Comp K σ₀) : ℝ)) * g (force i b.val σ.val) :=
    funext (childMean_eq_force K σ₀ i hi g)
  rw [he]
  exact F2.Ent_mix_le hμ (fun _ => by positivity) (fun _ _ => hg _)

theorem increments_telescope (A : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (A (k + 1) - A k) = A n - A 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

def completionPartition (K : Finset α) (σ₀ : α ≃ β) (i : α) (hi : i ∉ K) :
    Comp K σ₀ ≃ Σ b : {b : β // Unused K σ₀ b}, Forced K σ₀ i b.val where
  toFun σ := ⟨⟨σ.val i, by
    intro a ha he
    have hae : a = i := σ.val.injective ((σ.property a ha).trans he)
    exact hi (hae ▸ ha)⟩, ⟨σ.val, σ.property, rfl⟩⟩
  invFun p := ⟨p.2.val, p.2.property.1⟩
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨b, hb⟩, ⟨τ, hτ, ht⟩⟩
    dsimp
    change τ i = b at ht
    subst b
    rfl


variable {X Y : Type*} [Fintype X] [Fintype Y]

def avg (f : X → ℝ) := E (fun _ => 1 / (Fintype.card X : ℝ)) f

theorem avg_equiv (e : X ≃ Y) (f : X → ℝ) (g : Y → ℝ)
    (h : ∀ x, f x = g (e x)) : avg f = avg g := by
  unfold avg E
  rw [Fintype.card_congr e]
  exact Fintype.sum_equiv e _ _ (fun x => by rw [h])

theorem avg_const [Nonempty X] (a : ℝ) : avg (fun _ : X => a) = a := by
  have hp : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg, E, nsmul_eq_mul, ← mul_assoc, hp]

theorem avg_sub (f g : X → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp [avg, E, mul_sub, Finset.sum_sub_distrib]

theorem avg_le {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (by positivity)

def cond (K : Finset α) (g : (α ≃ β) → ℝ) (s : α ≃ β) :=
  avg fun t : Comp K s => g t.val

def sameComp {K : Finset α} {s t : α ≃ β} (h : Agree K s t) :
    Comp K s ≃ Comp K t :=
  Equiv.subtypeEquivRight fun _ =>
    ⟨fun hu a ha => (hu a ha).trans (h a ha).symm,
     fun hu a ha => (hu a ha).trans (h a ha)⟩

theorem cond_eq {K : Finset α} {s t : α ≃ β} (h : Agree K s t) (g : (α ≃ β) → ℝ) :
    cond K g s = cond K g t :=
  avg_equiv (sameComp h) _ _ (fun _ => rfl)

def flipComp (K : Finset α) : (Σ s : α ≃ β, Comp K s) ≃ (Σ s : α ≃ β, Comp K s) where
  toFun p := ⟨p.2.val, p.1, fun a ha => (p.2.property a ha).symm⟩
  invFun p := ⟨p.2.val, p.1, fun a ha => (p.2.property a ha).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem avg_cond (K : Finset α) (g : (α ≃ β) → ℝ) : avg (cond K g) = avg g := by
  have hc (s : α ≃ β) : avg (fun _ : Comp K s => g s) = g s := by
    letI : Nonempty (Comp K s) := ⟨⟨s, fun _ _ => rfl⟩⟩
    exact avg_const _
  calc
    _ = avg (fun s => avg (fun _ : Comp K s => g s)) := by
      unfold cond avg E
      simp only [Finset.mul_sum]
      let w (p : Σ s : α ≃ β, Comp K s) := 1 / (Fintype.card (α ≃ β) : ℝ) * (1 / (Fintype.card (Comp K p.1) : ℝ) * g p.2.val)
      let v (p : Σ s : α ≃ β, Comp K s) := 1 / (Fintype.card (α ≃ β) : ℝ) * (1 / (Fintype.card (Comp K p.1) : ℝ) * g p.1)
      rw [← Fintype.sum_sigma w, ← Fintype.sum_sigma v]
      apply Fintype.sum_equiv (flipComp K)
      intro p
      dsimp [w, v, flipComp]
      rw [Fintype.card_congr (sameComp p.2.property)]
    _ = _ := by simp_rw [hc]

def restEquiv (K : Finset α) (s : α ≃ β) (t : Comp K s) :
    Rest K ≃ {b : β // Unused K s b} where
  toFun j := ⟨t.val j.val, fun a ha e =>
    j.property ((t.val.injective ((t.property a ha).trans e)) ▸ ha)⟩
  invFun b := ⟨t.val.symm b.val, symm_not_mem b.property t.property⟩
  left_inv _ := Subtype.ext (t.val.symm_apply_apply _)
  right_inv _ := Subtype.ext (t.val.apply_symm_apply _)

theorem avg_partition (K : Finset α) (s : α ≃ β) (i : α) (hi : i ∉ K)
    (g : (α ≃ β) → ℝ) :
    cond K g s = avg (childMean K s i g) := by
  let e := completionPartition K s i hi
  unfold cond avg E childMean
  rw [← Equiv.sum_comp e.symm, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro b _
  rw [card_comp K s i b.val hi b.property,
    Fintype.card_congr (restEquiv K s ⟨s, fun _ _ => rfl⟩), ← Finset.mul_sum]
  dsimp [e, completionPartition]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

def gap (φ : ℝ → ℝ) (f : X → ℝ) := avg (fun x => φ (f x)) - φ (avg f)

def stage (φ : ℝ → ℝ) (K : Finset α) (g : (α ≃ β) → ℝ) :=
  avg fun s => φ (cond K g s)

theorem increment_eq (φ : ℝ → ℝ) (K : Finset α) (i : α) (hi : i ∉ K)
    (g : (α ≃ β) → ℝ) :
    stage φ (insert i K) g - stage φ K g =
      avg fun s => gap φ (childMean K s i g) := by
  unfold stage
  rw [← avg_cond K (fun s => φ (cond (insert i K) g s)), ← avg_sub]
  congr 1
  funext s
  unfold gap
  rw [← avg_partition K s i hi g, avg_partition K s i hi (fun t => φ (cond (insert i K) g t))]
  congr 2
  funext b
  letI : Nonempty (Forced K s i b.val) :=
    ⟨⟨force i b.val s, agree_force hi b.property (fun _ _ => rfl), force_apply_self ..⟩⟩
  have he (t : Forced K s i b.val) : cond (insert i K) g t.val = childMean K s i g b := by
    let e : Forced K s i b.val ≃ Comp (insert i K) t.val :=
      Equiv.subtypeEquivRight (forced_iff K s t.val i b.val t.property.1 t.property.2)
    unfold cond childMean
    rw [← avg_equiv e (fun u => g u.val) _ (fun _ => rfl)]
    unfold avg E
    rw [← Finset.mul_sum]
    ring
  unfold childMean
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀]
  · rfl
  · exact_mod_cast Fintype.card_ne_zero

def localGap (φ : ℝ → ℝ) (K : Finset α) (i : α) (g : (α ≃ β) → ℝ) (s : α ≃ β) :=
  gap φ fun j : Rest K => g ((Equiv.swap i j.val).trans s)

theorem increment_le (φ : ℝ → ℝ) (K : Finset α) (i : α) (hi : i ∉ K)
    (g : (α ≃ β) → ℝ)
    (hm : ∀ s, gap φ (childMean K s i g) ≤ avg fun t : Comp K s =>
      gap φ fun b : {b // Unused K s b} => g (force i b.val t.val)) :
    stage φ (insert i K) g - stage φ K g ≤ avg (localGap φ K i g) := by
  rw [increment_eq φ K i hi, ← avg_cond K (localGap φ K i g)]
  apply avg_le
  intro s
  refine (hm s).trans (avg_le fun t => le_of_eq ?_)
  unfold localGap gap
  congr 1
  · symm
    apply avg_equiv (restEquiv K s t)
    intro j
    simp [force, restEquiv]
  · congr 1
    symm
    apply avg_equiv (restEquiv K s t)
    intro j
    simp [force, restEquiv]

theorem avg_comm (f : X → Y → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg fun x => f x y) := by
  unfold avg E
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem centered [Nonempty X] (f : X → ℝ) :
    gap (fun x => x ^ 2) f = avg fun x => (f x - avg f) ^ 2 := by
  have h : avg (fun x => 2 * avg f * f x) = 2 * avg f * avg f := by
    generalize 2 * avg f = a
    unfold avg E
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  simp_rw [show ∀ x : X, (f x - avg f)^2 = f x ^ 2 - (2 * avg f * f x - avg f ^ 2)
    from fun x => by ring]
  rw [avg_sub, avg_sub, h, avg_const]
  unfold gap
  ring

theorem Var_avg_le [Nonempty X] [Nonempty Y] (f : X → Y → ℝ) :
    Var (fun _ : Y => 1 / (Fintype.card Y : ℝ)) (fun y => avg fun x => f x y) ≤
      avg fun x => Var (fun _ : Y => 1 / (Fintype.card Y : ℝ)) (f x) := by
  change gap (fun z => z ^ 2) (fun y => avg fun x => f x y) ≤
    avg fun x => gap (fun z => z ^ 2) (f x)
  simp_rw [centered]
  rw [← avg_comm f, avg_comm (fun x y => (f x y - avg (f x)) ^ 2)]
  apply avg_le
  intro y
  rw [← avg_sub]
  apply sub_nonneg.mp
  change 0 ≤ gap (fun z => z ^ 2) (fun x => f x y - avg (f x))
  rw [centered]
  exact F2.E_nonneg (fun _ => by positivity) (fun _ => sq_nonneg _)

theorem stage_telescope [Nonempty (α ≃ β)] (φ : ℝ → ℝ)
    (o : Fin (Fintype.card α) ≃ α) (g : (α ≃ β) → ℝ) :
    (∑ k : Fin (Fintype.card α),
      (stage φ (known o (k.val + 1)) g - stage φ (known o k.val) g)) = gap φ g := by
  have h0 (s : α ≃ β) : cond ∅ g s = avg g := by
    let e : Comp ∅ s ≃ (α ≃ β) :=
      ⟨Subtype.val, fun t => ⟨t, by simp [Agree]⟩, fun _ => rfl, fun _ => rfl⟩
    exact avg_equiv e _ _ (fun _ => rfl)
  have hn (s : α ≃ β) : cond Finset.univ g s = g s := by
    letI : Nonempty (Comp Finset.univ s) := ⟨⟨s, fun _ _ => rfl⟩⟩
    have h (t : Comp Finset.univ s) : t.val = s :=
      Equiv.ext fun a => t.property a (Finset.mem_univ _)
    unfold cond
    simp_rw [h, avg_const]
  rw [← Finset.sum_range (fun k => stage φ (known o (k+1)) g - stage φ (known o k) g),
    increments_telescope (fun k => stage φ (known o k) g), known_last, known_zero]
  unfold stage gap
  simp_rw [hn, h0, avg_const]

theorem fixedOrder_le [Nonempty (α ≃ β)] (φ : ℝ → ℝ)
    (o : Fin (Fintype.card α) ≃ α) (g : (α ≃ β) → ℝ)
    (hm : ∀ (K : Finset α) (i : α), i ∉ K → ∀ s, gap φ (childMean K s i g) ≤
      avg fun t : Comp K s => gap φ fun b : {b // Unused K s b} => g (force i b.val t.val)) :
    gap φ g ≤ ∑ k : Fin (Fintype.card α), avg (localGap φ (known o k.val) (o k) g) := by
  rw [← stage_telescope φ o g]
  apply Finset.sum_le_sum
  intro k _
  rw [known_succ]
  exact increment_le φ _ _ (next_not_known o k) g (hm _ _ (next_not_known o k))

theorem Ent_fixedOrder_le [Nonempty (α ≃ β)] (o : Fin (Fintype.card α) ≃ α)
    (g : (α ≃ β) → ℝ) (hg : ∀ s, 0 ≤ g s) :
    Ent (fun _ => 1 / (Fintype.card (α ≃ β) : ℝ)) g ≤
      ∑ k : Fin (Fintype.card α), avg (localGap (fun z => z * Real.log z) (known o k.val) (o k) g) :=
  fixedOrder_le (fun z => z * Real.log z) o g fun K i hi s =>
    Ent_childMean_le K s i hi g hg (fun _ => 1 / (Fintype.card {b // Unused K s b} : ℝ))
      (fun _ => by positivity)

theorem Var_fixedOrder_le [Nonempty (α ≃ β)] (o : Fin (Fintype.card α) ≃ α)
    (g : (α ≃ β) → ℝ) :
    Var (fun _ => 1 / (Fintype.card (α ≃ β) : ℝ)) g ≤
      ∑ k : Fin (Fintype.card α), avg (localGap (fun z => z ^ 2) (known o k.val) (o k) g) := by
  apply fixedOrder_le (fun z => z ^ 2) o g
  intro K i hi s
  let t : Comp K s := ⟨s, fun _ _ => rfl⟩
  letI : Nonempty (Comp K s) := ⟨t⟩
  letI : Nonempty {b // Unused K s b} := ⟨restEquiv K s t ⟨i, hi⟩⟩
  rw [funext (childMean_eq_force K s i hi g)]
  exact Var_avg_le (fun u : Comp K s => fun b : {b // Unused K s b} => g (force i b.val u.val))

end DG.H2
