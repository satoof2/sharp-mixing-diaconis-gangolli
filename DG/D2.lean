import DG.D1

noncomputable section
set_option linter.unusedSectionVars false
open scoped BigOperators
namespace DG.D2
open DG DG.D1

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Uniform distribution -/

theorem π_pos [Nonempty α] (y : α) : 0 < (π y : ℝ) := by
  simp only [π]
  exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos)

theorem sum_π [Nonempty α] : ∑ y : α, π y = 1 := by
  simp only [π, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

theorem prob_π [Nonempty α] : Prob (π : α → ℝ) := ⟨fun y => (π_pos y).le, sum_π⟩

theorem stationary_of_doubly {H : Kernel α} (hD : IsDoublyStochastic H) (y : α) :
    ∑ z, π z * H z y = π y := by
  simp only [π]
  rw [← Finset.mul_sum, hD y, mul_one]

/-! ### Signed difference and total variation -/

/-- Signed difference `H^t(x,·) - π`. -/
def diff (H : Kernel α) (x : α) (t : ℕ) (y : α) : ℝ := powK H t x y - π y

theorem dist_eq (H : Kernel α) (x : α) (t : ℕ) :
    dist H x t = (∑ y, |diff H x t y|) / 2 := rfl

theorem sum_diff [Nonempty α] {H : Kernel α} (hM : IsMarkov H) (x : α) (t : ℕ) :
    ∑ y, diff H x t y = 0 := by
  simp only [diff, Finset.sum_sub_distrib, (isMarkov_powK hM t x).2, sum_π, sub_self]

theorem dist_nonneg (H : Kernel α) (x : α) (t : ℕ) : 0 ≤ dist H x t := by
  rw [dist_eq]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem dist_le_one [Nonempty α] {H : Kernel α} (hM : IsMarkov H) (x : α) (t : ℕ) :
    dist H x t ≤ 1 := by
  rw [dist_eq]
  have h : ∑ y, |diff H x t y| ≤ ∑ y, (powK H t x y + π y) :=
    Finset.sum_le_sum fun y _ => by
      unfold diff
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg ((isMarkov_powK hM t x).1 y), abs_of_nonneg (π_pos y).le]
  rw [Finset.sum_add_distrib, (isMarkov_powK hM t x).2, sum_π] at h
  linarith

/-- For a signed vector of total sum zero, every event has mass at most half
the `ℓ¹` norm. -/
theorem abs_sum_le_half_of_sum_zero (ρ : α → ℝ) (h0 : ∑ y, ρ y = 0) (A : Finset α) :
    |∑ y ∈ A, ρ y| ≤ (∑ y, |ρ y|) / 2 := by
  have hsplit : ∑ y ∈ A, ρ y + ∑ y ∈ Aᶜ, ρ y = 0 := by
    rw [Finset.sum_add_sum_compl]; exact h0
  have h1 : |∑ y ∈ A, ρ y| ≤ ∑ y ∈ A, |ρ y| := Finset.abs_sum_le_sum_abs _ _
  have h2 : |∑ y ∈ A, ρ y| ≤ ∑ y ∈ Aᶜ, |ρ y| := by
    have : ∑ y ∈ A, ρ y = -∑ y ∈ Aᶜ, ρ y := by linarith
    rw [this, abs_neg]; exact Finset.abs_sum_le_sum_abs _ _
  have h3 : ∑ y ∈ A, |ρ y| + ∑ y ∈ Aᶜ, |ρ y| = ∑ y, |ρ y| :=
    Finset.sum_add_sum_compl _ _
  linarith

/-- Event evaluation: probability differences are bounded by TV. -/
theorem abs_event_le_dist [Nonempty α] {H : Kernel α} (hM : IsMarkov H) (x : α) (t : ℕ)
    (A : Finset α) :
    |∑ y ∈ A, powK H t x y - ∑ y ∈ A, π y| ≤ dist H x t := by
  rw [← Finset.sum_sub_distrib, dist_eq]
  exact abs_sum_le_half_of_sum_zero (diff H x t) (sum_diff hM x t) A

theorem event_sub_le_dist [Nonempty α] {H : Kernel α} (hM : IsMarkov H) (x : α) (t : ℕ)
    (A : Finset α) :
    ∑ y ∈ A, powK H t x y - ∑ y ∈ A, π y ≤ dist H x t :=
  (le_abs_self _).trans (abs_event_le_dist hM x t A)

theorem event_sub_le_dist' [Nonempty α] {H : Kernel α} (hM : IsMarkov H) (x : α) (t : ℕ)
    (A : Finset α) :
    ∑ y ∈ A, π y - ∑ y ∈ A, powK H t x y ≤ dist H x t :=
  (neg_le_abs _).trans' (by linarith) |>.trans (abs_event_le_dist hM x t A)

/-- TV equals the positive mass of the signed difference. -/
theorem dist_eq_sum_pos [Nonempty α] {H : Kernel α} (hM : IsMarkov H) (x : α) (t : ℕ) :
    dist H x t = ∑ y, max (diff H x t y) 0 := by
  have h : ∀ r : ℝ, |r| = 2 * max r 0 - r := by
    intro r
    rcases le_total r 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h]; ring
    · rw [abs_of_nonneg h, max_eq_left h]; ring
  rw [dist_eq]
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_diff hM]
  ring

/-- TV is attained by the event where `H^t(x,·)` exceeds `π`. -/
theorem dist_eq_event [Nonempty α] {H : Kernel α} (hM : IsMarkov H) (x : α) (t : ℕ) :
    dist H x t = ∑ y ∈ Finset.univ.filter (fun y => π y < powK H t x y),
      (powK H t x y - π y) := by
  rw [dist_eq_sum_pos hM, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [diff]
  split_ifs with h
  · exact max_eq_left (by linarith)
  · exact max_eq_right (by linarith)

theorem exists_event_eq_dist [Nonempty α] {H : Kernel α} (hM : IsMarkov H) (x : α)
    (t : ℕ) : ∃ A : Finset α, ∑ y ∈ A, powK H t x y - ∑ y ∈ A, π y = dist H x t :=
  ⟨_, by rw [← Finset.sum_sub_distrib, dist_eq_event hM]⟩

/-! ### Monotonicity -/

theorem diff_succ {H : Kernel α} (hD : IsDoublyStochastic H) (x : α) (t : ℕ) (y : α) :
    diff H x (t + 1) y = ∑ z, diff H x t z * H z y := by
  simp only [diff, powK_succ, sub_mul, Finset.sum_sub_distrib, stationary_of_doubly hD]

theorem dist_succ_le {H : Kernel α} (hM : IsMarkov H) (hD : IsDoublyStochastic H)
    (x : α) (t : ℕ) : dist H x (t + 1) ≤ dist H x t := by
  rw [dist_eq, dist_eq]
  have key : ∑ y, |diff H x (t + 1) y| ≤ ∑ z, |diff H x t z| :=
    calc ∑ y, |diff H x (t + 1) y| = ∑ y, |∑ z, diff H x t z * H z y| := by
          simp only [diff_succ hD]
      _ ≤ ∑ y, ∑ z, |diff H x t z| * H z y := Finset.sum_le_sum fun y _ => by
          refine (Finset.abs_sum_le_sum_abs _ _).trans
            (le_of_eq (Finset.sum_congr rfl fun z _ => ?_))
          rw [abs_mul, abs_of_nonneg ((hM z).1 y)]
      _ = ∑ z, |diff H x t z| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.mul_sum, (hM z).2, mul_one]
  linarith

theorem dist_antitone {H : Kernel α} (hM : IsMarkov H) (hD : IsDoublyStochastic H)
    (x : α) : Antitone (fun t => dist H x t) :=
  antitone_nat_of_succ_le fun t => dist_succ_le hM hD x t

theorem dist_le_of_le {H : Kernel α} (hM : IsMarkov H) (hD : IsDoublyStochastic H)
    (x : α) {s t : ℕ} (h : s ≤ t) : dist H x t ≤ dist H x s :=
  dist_antitone hM hD x h

theorem dist_succ_le_of_symm {H : Kernel α} (hM : IsMarkov H) (hS : IsSymm H)
    (x : α) (t : ℕ) : dist H x (t + 1) ≤ dist H x t :=
  dist_succ_le hM (doubly_of_symm hM hS) x t

theorem dist_le_of_le_of_symm {H : Kernel α} (hM : IsMarkov H) (hS : IsSymm H)
    (x : α) {s t : ℕ} (h : s ≤ t) : dist H x t ≤ dist H x s :=
  dist_le_of_le hM (doubly_of_symm hM hS) x h

/-! ### Hitting and mixing times -/

theorem dist_tHit_le {H : Kernel α} {x : α} {ε : ℝ} (h : ∃ t, dist H x t ≤ ε) :
    dist H x (tHit H x ε) ≤ ε :=
  Nat.sInf_mem h

theorem tHit_le_of_dist_le {H : Kernel α} {x : α} {ε : ℝ} {t : ℕ}
    (h : dist H x t ≤ ε) : tHit H x ε ≤ t :=
  Nat.sInf_le h

theorem tHit_le_iff {H : Kernel α} (hM : IsMarkov H) (hD : IsDoublyStochastic H)
    {x : α} {ε : ℝ} (hx : ∃ t, dist H x t ≤ ε) (t : ℕ) :
    tHit H x ε ≤ t ↔ dist H x t ≤ ε :=
  ⟨fun h => (dist_le_of_le hM hD x h).trans (dist_tHit_le hx), tHit_le_of_dist_le⟩

theorem lt_tHit_iff {H : Kernel α} (hM : IsMarkov H) (hD : IsDoublyStochastic H)
    {x : α} {ε : ℝ} (hx : ∃ t, dist H x t ≤ ε) (t : ℕ) :
    t < tHit H x ε ↔ ε < dist H x t := by
  rw [← not_le, ← not_le, tHit_le_iff hM hD hx]

theorem tHit_le_iff_of_hit {H : Kernel α} (hM : IsMarkov H) (hD : IsDoublyStochastic H)
    {ε : ℝ} (hH : HitExists H ε) (x : α) (t : ℕ) :
    tHit H x ε ≤ t ↔ dist H x t ≤ ε :=
  tHit_le_iff hM hD (hH x) t

theorem tHit_le_tMix (H : Kernel α) (ε : ℝ) (x : α) : tHit H x ε ≤ tMix H ε :=
  Finset.le_sup (f := fun x => tHit H x ε) (Finset.mem_univ x)

theorem tMix_le_iff {H : Kernel α} (hM : IsMarkov H) (hD : IsDoublyStochastic H)
    {ε : ℝ} (hH : HitExists H ε) (t : ℕ) :
    tMix H ε ≤ t ↔ ∀ x, dist H x t ≤ ε := by
  unfold tMix
  rw [Finset.sup_le_iff]
  simp only [Finset.mem_univ, true_implies]
  exact forall_congr' fun x => tHit_le_iff hM hD (hH x) t

theorem lt_tMix_iff {H : Kernel α} (hM : IsMarkov H) (hD : IsDoublyStochastic H)
    {ε : ℝ} (hH : HitExists H ε) (t : ℕ) :
    t < tMix H ε ↔ ∃ x, ε < dist H x t := by
  rw [← not_le, tMix_le_iff hM hD hH]
  push_neg
  rfl

theorem dist_tMix_le {H : Kernel α} (hM : IsMarkov H) (hD : IsDoublyStochastic H)
    {ε : ℝ} (hH : HitExists H ε) (x : α) : dist H x (tMix H ε) ≤ ε :=
  (tMix_le_iff hM hD hH _).1 le_rfl x

theorem tHit_le_iff_of_symm {H : Kernel α} (hM : IsMarkov H) (hS : IsSymm H)
    {ε : ℝ} (hH : HitExists H ε) (x : α) (t : ℕ) :
    tHit H x ε ≤ t ↔ dist H x t ≤ ε :=
  tHit_le_iff_of_hit hM (doubly_of_symm hM hS) hH x t

theorem tMix_le_iff_of_symm {H : Kernel α} (hM : IsMarkov H) (hS : IsSymm H)
    {ε : ℝ} (hH : HitExists H ε) (t : ℕ) :
    tMix H ε ≤ t ↔ ∀ x, dist H x t ≤ ε :=
  tMix_le_iff hM (doubly_of_symm hM hS) hH t

theorem lt_tMix_iff_of_symm {H : Kernel α} (hM : IsMarkov H) (hS : IsSymm H)
    {ε : ℝ} (hH : HitExists H ε) (t : ℕ) :
    t < tMix H ε ↔ ∃ x, ε < dist H x t :=
  lt_tMix_iff hM (doubly_of_symm hM hS) hH t

/-! ### Density representation -/

/-- Density of `H^t(x,·)` with respect to `π`. -/
def dens (H : Kernel α) (x : α) (t : ℕ) (y : α) : ℝ := powK H t x y / π y

theorem dens_eq_card_mul (H : Kernel α) (x : α) (t : ℕ) (y : α) :
    dens H x t y = (Fintype.card α : ℝ) * powK H t x y := by
  simp only [dens, π, div_inv_eq_mul, mul_comm]

theorem dens_zero (H : Kernel α) (x y : α) :
    dens H x 0 y = if x = y then (Fintype.card α : ℝ) else 0 := by
  rw [dens_eq_card_mul, powK_zero]
  split_ifs <;> simp

theorem dens_succ {H : Kernel α} (hS : IsSymm H) (x : α) (t : ℕ) :
    dens H x (t + 1) = act H (dens H x t) := by
  funext y
  simp only [dens_eq_card_mul, act, E, powK_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hS z y]; ring

theorem dens_eq_act {H : Kernel α} (hS : IsSymm H) (x : α) (t : ℕ) :
    dens H x t = act (powK H t) (dens H x 0) := by
  induction t with
  | zero => rw [act_powK_zero]
  | succ t ih => rw [dens_succ hS, ih, act_powK_succ']

theorem density_dens [Nonempty α] {H : Kernel α} (hM : IsMarkov H) (x : α) (t : ℕ) :
    Density π (dens H x t) := by
  refine ⟨fun y => div_nonneg ((isMarkov_powK hM t x).1 y) (π_pos y).le, ?_⟩
  simp only [E]
  rw [← (isMarkov_powK hM t x).2]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [dens]
  field_simp [(π_pos y).ne']

theorem diff_eq_dens [Nonempty α] (H : Kernel α) (x : α) (t : ℕ) (y : α) :
    diff H x t y = π y * (dens H x t y - 1) := by
  simp only [diff, dens]
  field_simp [(π_pos y).ne']

theorem dist_eq_dens [Nonempty α] (H : Kernel α) (x : α) (t : ℕ) :
    dist H x t = E π (fun y => |dens H x t y - 1|) / 2 := by
  rw [dist_eq]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [diff_eq_dens, abs_mul, abs_of_nonneg (π_pos y).le]

theorem dist_eq_dens_pos [Nonempty α] {H : Kernel α} (hM : IsMarkov H) (x : α) (t : ℕ) :
    dist H x t = E π (fun y => max (dens H x t y - 1) 0) := by
  rw [dist_eq_sum_pos hM]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [diff_eq_dens, mul_max_of_nonneg _ _ (π_pos y).le, mul_zero]

end DG.D2
