import DG.H2
import DG.H3
import DG.F1

noncomputable section
namespace DG.H4
open H2 H3 H1
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable
variable {D : ℕ} {B : Margins D}

private def revealed {n : ℕ} {α : Type} [Fintype α] (o : Fin n ≃ α) (k : Fin n) :=
  Finset.univ.filter fun a => (o.symm a).val < k.val

private theorem fixed {n : ℕ} {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (o : Fin n ≃ α) (φ : ℝ → ℝ) (g : (α ≃ β) → ℝ)
    (h : ∀ p : Fin (Fintype.card α) ≃ α, gap φ g ≤
      ∑ k : Fin (Fintype.card α), avg (localGap φ (known p k.val) (p k) g)) :
    gap φ g ≤ ∑ k : Fin n, avg (localGap φ (revealed o k) (o k) g) := by
  have e : n = Fintype.card α := (Fintype.card_fin n).symm.trans (Fintype.card_congr o)
  subst n
  exact h o

private def tailEquiv (o : Order B) (k : Fin B.N) :
    Rest (revealed o k) ≃ ↥(Finset.Ici k) :=
  o.symm.subtypeEquiv fun a => by simp only [revealed, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Finset.mem_Ici]; rfl

theorem step_E (o : Order B) (k : Fin B.N) (s : Matching B) (f : Matching B → ℝ) :
    E (stepLaw o k s) f =
      avg fun j : Rest (revealed o k) => f (swapMatching s (o k) j.val) := by
  rw [avg_equiv (tailEquiv o k) _ (fun j => f (swapMatching s (o k) (o j.val)))
    (fun j => by simp [tailEquiv])]
  unfold avg E stepLaw
  rw [← Finset.mul_sum, Fintype.card_coe, Fin.card_Ici, Finset.sum_coe_sort
    (Finset.Ici k) (fun j => f (swapMatching s (o k) (o j)))]
  have hi : Finset.Ici k = insert k (Finset.Ioi k) := by
    ext j
    simp only [Finset.mem_Ici, Finset.mem_insert, Finset.mem_Ioi]
    exact le_iff_eq_or_lt.trans (or_congr eq_comm Iff.rfl)
  rw [hi, Finset.sum_insert (by simp)]
  simp only [div_mul_eq_mul_div, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul, ite_mul, one_mul, zero_mul, swapMatching_self]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp

theorem step_prob (o : Order B) (k : Fin B.N) (s : Matching B) :
    Prob (stepLaw o k s) := by
  refine ⟨fun t => by unfold stepLaw; positivity, ?_⟩
  letI : Nonempty (Rest (revealed o k)) :=
    ⟨(tailEquiv o k).symm ⟨k, Finset.mem_Ici.mpr le_rfl⟩⟩
  simpa [E, avg_const] using step_E o k s (fun _ => 1)

local instance orders (B : Margins D) : Nonempty (Order B) :=
  ⟨Fintype.equivOfCardEq ((Fintype.card_fin _).trans (card_rowSlot B).symm)⟩

theorem order_E (k : Fin B.N) (s : Matching B) (f : Matching B → ℝ) :
    E (orderLaw k s) f = avg fun o => E (stepLaw o k s) f := by
  unfold avg E orderLaw
  simp only [div_eq_inv_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_one]
  rw [Finset.sum_comm]

theorem order_prob (k : Fin B.N) (s : Matching B) : Prob (orderLaw k s) := by
  refine ⟨fun t => div_nonneg (Finset.sum_nonneg fun o _ => (step_prob o k s).1 t)
    (by positivity), ?_⟩
  have h := order_E k s (fun _ => 1)
  simp only [E, mul_one, (step_prob _ k s).2, avg_const] at h
  exact h

def cost (φ : ℝ → ℝ) (g : Matching B → ℝ) (k : Fin B.N) (s : Matching B)
    (o : Order B) :=
  E (stepLaw o k s) (fun t => φ (g t)) - φ (E (stepLaw o k s) g)

private theorem last_cost (φ : ℝ → ℝ) (g : Matching B → ℝ) (k : Fin B.N)
    (hk : k.val + 1 = B.N) (s : Matching B) (o : Order B) : cost φ g k s o = 0 := by
  have he : Finset.Ioi k = ∅ := by
    ext j
    simp only [Finset.mem_Ioi, Finset.not_mem_empty, iff_false, Fin.lt_def]
    omega
  simp [cost, E, stepLaw, he, show B.N - k.val = 1 by omega]

private theorem avg_sum {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    avg (fun x => ∑ y, f x y) = ∑ y, avg fun x => f x y := by
  unfold avg E
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem aggregate (φ : ℝ → ℝ) (g c : Matching B → ℝ)
    (hf : ∀ o : Order B, gap φ g ≤ ∑ k : Fin B.N,
      avg (localGap φ (revealed o k) (o k) g))
    (hc : ∀ k : Fin B.N, ∀ s, avg (cost φ g k s) ≤ c s) :
    gap φ g ≤ (↑(B.N - 1) : ℝ) * avg c := by
  let A (k : Fin B.N) := avg fun s => avg (cost φ g k s)
  have bound : gap φ g ≤ ∑ k, A k := by
    calc
      _ = avg (fun _ : Order B => gap φ g) := (avg_const _).symm
      _ ≤ avg (fun o : Order B => ∑ k : Fin B.N, avg fun s => cost φ g k s o) := by
        apply avg_le
        intro o
        simp only [cost, step_E]
        exact hf o
      _ = _ := by
        rw [avg_sum]
        exact Finset.sum_congr rfl fun k _ => avg_comm (fun o s => cost φ g k s o)
  apply bound.trans
  by_cases hn : B.N = 0
  · haveI : IsEmpty (Fin B.N) := ⟨fun k => by have := k.isLt; omega⟩
    simp [hn]
  let l : Fin B.N := ⟨B.N - 1, by omega⟩
  have hl : A l = 0 := by
    have e : l.val + 1 = B.N := by dsimp [l]; omega
    simp only [A, show cost φ g l = fun _ _ => 0 from funext fun s =>
      funext (last_cost φ g l e s), avg_const]
    simp [avg,E]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ l), hl, add_zero]
  calc
    _ ≤ ∑ _k ∈ Finset.univ.erase l, avg c :=
      Finset.sum_le_sum fun k _ => avg_le (hc k)
    _ = _ := by simp [Finset.card_erase_of_mem]

private theorem entropy_step (g : Matching B → ℝ) (hg : ∀ s, 0 ≤ g s)
    (k : Fin B.N) (s : Matching B) :
    avg (cost (fun z => z * Real.log z) g k s) ≤ 2 * Ent (S B s) g := by
  have hp : Prob (fun _ : Order B => 1 / (Fintype.card (Order B) : ℝ)) := by
    refine ⟨fun _ => by positivity, ?_⟩
    simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_ne_zero]
  have h := F1.Ent_law_concave (vs := fun o => stepLaw o k s) hp
    (fun o => (step_prob o k s).1) hg
  have he : (fun t => ∑ o : Order B, 1 / (Fintype.card (Order B) : ℝ) * stepLaw o k s t)
      = orderLaw k s := by
    funext t
    rw [← Finset.mul_sum, orderLaw]
    ring
  rw [he] at h
  exact h.trans (F1.Ent_le_of_law_le (order_prob k s) (S_markov B s) hg
    (orderLaw_le_two_S k s))

private theorem avg_mul {X : Type} [Fintype X] (a : ℝ) (f : X → ℝ) :
    avg (fun x => a * f x) = a * avg f := by
  unfold avg E
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem Ent_le (g : Matching B → ℝ) (hg : ∀ s, 0 ≤ g s) :
    Ent (u B) g ≤ 2 * (↑(B.N - 1) : ℝ) * E (u B) (fun s => Ent (S B s) g) := by
  letI : Nonempty (Matching B) := ⟨canonicalMatching B⟩
  have h := aggregate (fun z => z * Real.log z) g (fun s => 2 * Ent (S B s) g)
    (fun o => fixed o _ g (fun p => Ent_fixedOrder_le p g hg)) (entropy_step g hg)
  rw [avg_mul, ← mul_assoc, mul_comm _ (2 : ℝ)] at h
  simpa only [gap, avg, one_div, Ent, u, π] using h

theorem Var_le_center {X : Type} [Fintype X] {v : X → ℝ} (hv : Prob v)
    (f : X → ℝ) (a : ℝ) : Var v f ≤ E v (fun x => (a - f x)^2) := by
  have he : E v (fun x => (a - f x)^2) = Var v f + (a - E v f)^2 := by
    unfold Var E
    simp_rw [show ∀ x, v x * (a - f x)^2 =
      v x * a^2 - 2 * a * (v x * f x) + v x * f x ^ 2 from fun x => by ring]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hv.2]
    ring
  rw [he]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem variance_step (f : Matching B → ℝ) (k : Fin B.N) (s : Matching B) :
    avg (cost (fun z => z ^ 2) f k s) ≤ 2 * E (S B s) (fun t => (f s - f t)^2) := by
  calc
    _ ≤ avg (fun o : Order B => E (stepLaw o k s) (fun t => (f s - f t)^2)) :=
      avg_le fun o => Var_le_center (step_prob o k s) f (f s)
    _ = _ := order_E k s (fun t => (f s - f t)^2) |>.symm
    _ ≤ _ := by
      unfold E
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t _ => by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (orderLaw_le_two_S k s t) (sq_nonneg _)

theorem Var_le (f : Matching B → ℝ) :
    Var (u B) f ≤ 4 * (B.N : ℝ) * Dir (S B) f := by
  letI : Nonempty (Matching B) := ⟨canonicalMatching B⟩
  let c := fun s => E (S B s) (fun t => (f s - f t)^2)
  have h := aggregate (fun z => z ^ 2) f (fun s => 2 * c s)
    (fun o => fixed o _ f (fun p => Var_fixedOrder_le p f)) (variance_step f)
  have hp : 0 ≤ avg c :=
    F1.E_nonneg (fun _ => by positivity) (fun s =>
      F1.E_nonneg (S_nonneg B s) (fun _ => sq_nonneg _))
  have hd : Dir (S B) f = avg c / 2 := by
    simp only [Dir, c, avg, E, π, one_div, Finset.mul_sum, mul_assoc]
  rw [avg_mul] at h
  rw [hd]
  calc
    _ ≤ (↑(B.N - 1) : ℝ) * (2 * avg c) := by
      simpa only [gap, avg, one_div, Var, u, π] using h
    _ ≤ (B.N : ℝ) * (2 * avg c) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.sub_le B.N 1) (by positivity)
    _ = _ := by ring

end DG.H4
