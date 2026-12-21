import DG.Core

noncomputable section
set_option linter.unusedSectionVars false
open scoped BigOperators
namespace DG.D1
open DG

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Composition of kernels. -/
def comp (H G : Kernel α) : Kernel α := fun x y => ∑ z, H x z * G z y

theorem powK_zero (H : Kernel α) (x y : α) :
    powK H 0 x y = if x = y then 1 else 0 := by
  simp [powK, Matrix.one_apply]

theorem powK_one (H : Kernel α) : powK H 1 = H := by
  simp [powK]; rfl

theorem powK_add (H : Kernel α) (s t : ℕ) (x y : α) :
    powK H (s + t) x y = ∑ z, powK H s x z * powK H t z y := by
  simp only [powK, pow_add, Matrix.mul_apply]

theorem powK_add_comp (H : Kernel α) (s t : ℕ) :
    powK H (s + t) = comp (powK H s) (powK H t) := by
  funext x y; exact powK_add H s t x y

theorem powK_succ (H : Kernel α) (t : ℕ) (x y : α) :
    powK H (t + 1) x y = ∑ z, powK H t x z * H z y := by
  rw [powK_add, powK_one]

theorem powK_succ' (H : Kernel α) (t : ℕ) (x y : α) :
    powK H (t + 1) x y = ∑ z, H x z * powK H t z y := by
  rw [Nat.add_comm, powK_add, powK_one]

theorem act_comp (H G : Kernel α) (f : α → ℝ) :
    act (comp H G) f = act H (act G f) := by
  funext x
  simp only [act, E, comp, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  ring

theorem act_powK_zero (H : Kernel α) (f : α → ℝ) : act (powK H 0) f = f := by
  funext x
  simp [act, E, powK_zero]

theorem act_powK_add (H : Kernel α) (s t : ℕ) (f : α → ℝ) :
    act (powK H (s + t)) f = act (powK H s) (act (powK H t) f) := by
  rw [powK_add_comp, act_comp]

theorem act_powK_succ (H : Kernel α) (t : ℕ) (f : α → ℝ) :
    act (powK H (t + 1)) f = act (powK H t) (act H f) := by
  rw [act_powK_add, powK_one]

theorem act_powK_succ' (H : Kernel α) (t : ℕ) (f : α → ℝ) :
    act (powK H (t + 1)) f = act H (act (powK H t) f) := by
  rw [Nat.add_comm, act_powK_add, powK_one]

theorem act_linear (H : Kernel α) (a b : ℝ) (f g : α → ℝ) :
    act H (fun x => a * f x + b * g x) = fun x => a * act H f x + b * act H g x := by
  funext x
  simp only [act, E, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun y _ => ?_ <;> ring

theorem act_const (H : Kernel α) (hH : IsMarkov H) (c : ℝ) :
    act H (fun _ => c) = fun _ => c := by
  funext x
  simp [act, E, ← Finset.sum_mul, (hH x).2]

/-- Markov property is preserved by composition. -/
theorem isMarkov_comp {H G : Kernel α} (hH : IsMarkov H) (hG : IsMarkov G) :
    IsMarkov (comp H G) := by
  intro x
  refine ⟨fun y => Finset.sum_nonneg fun z _ => mul_nonneg ((hH x).1 z) ((hG z).1 y), ?_⟩
  simp only [comp]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, (hG _).2, (hH x).2]

theorem isMarkov_powK {H : Kernel α} (hH : IsMarkov H) (t : ℕ) :
    IsMarkov (powK H t) := by
  induction t with
  | zero =>
    intro x
    refine ⟨fun y => ?_, ?_⟩
    · rw [powK_zero]; split_ifs <;> norm_num
    · simp [powK_zero]
  | succ t ih =>
    have h : powK H (t + 1) = comp (powK H t) H := by
      rw [powK_add_comp, powK_one]
    rw [h]; exact isMarkov_comp ih hH

/-- Symmetric kernel. -/
def IsSymm (H : Kernel α) : Prop := ∀ x y, H x y = H y x

theorem isSymm_powK {H : Kernel α} (hH : IsSymm H) (t : ℕ) :
    IsSymm (powK H t) := by
  induction t with
  | zero =>
    intro x y; simp only [powK_zero]
    by_cases h : x = y
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
  | succ t ih =>
    intro x y
    rw [powK_succ, powK_succ']
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ih x z, hH z y, mul_comm]

/-- The uniform distribution is stationary: column sums equal one. -/
def IsDoublyStochastic (H : Kernel α) : Prop := ∀ y, ∑ x, H x y = 1

theorem doubly_of_symm {H : Kernel α} (hM : IsMarkov H) (hS : IsSymm H) :
    IsDoublyStochastic H := by
  intro y
  rw [← (hM y).2]
  exact Finset.sum_congr rfl fun x _ => hS x y

theorem doubly_comp {H G : Kernel α} (hH : IsDoublyStochastic H)
    (hG : IsDoublyStochastic G) : IsDoublyStochastic (comp H G) := by
  intro y
  simp only [comp]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  rw [← hG y]
  exact Finset.sum_congr rfl fun z _ => by rw [hH z, one_mul]

theorem doubly_powK {H : Kernel α} (hH : IsDoublyStochastic H) (t : ℕ) :
    IsDoublyStochastic (powK H t) := by
  induction t with
  | zero => intro y; simp [powK_zero]
  | succ t ih =>
    have h : powK H (t + 1) = comp (powK H t) H := by
      rw [powK_add_comp, powK_one]
    rw [h]; exact doubly_comp ih hH

/-- Stationary mean preservation. -/
theorem E_π_act {H : Kernel α} (hH : IsDoublyStochastic H) (f : α → ℝ) :
    E π (act H f) = E π f := by
  simp only [E, act, π, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have : ∑ x, (Fintype.card α : ℝ)⁻¹ * (H x y * f y)
      = (Fintype.card α : ℝ)⁻¹ * f y * ∑ x, H x y := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [this, hH y, mul_one]

theorem E_π_act_powK {H : Kernel α} (hH : IsDoublyStochastic H) (t : ℕ)
    (f : α → ℝ) : E π (act (powK H t) f) = E π f :=
  E_π_act (doubly_powK hH t) f

theorem E_π_act_of_symm {H : Kernel α} (hM : IsMarkov H) (hS : IsSymm H)
    (t : ℕ) (f : α → ℝ) : E π (act (powK H t) f) = E π f :=
  E_π_act_powK (doubly_of_symm hM hS) t f

end DG.D1
