import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin

noncomputable section
open scoped BigOperators
namespace DG
local instance : DecidablePred (fun p : Prop => p) := Classical.propDecidable

structure Margins (D : ℕ) where
  I : ℕ
  J : ℕ
  N : ℕ
  r : Fin I → ℕ
  c : Fin J → ℕ
  r_pos : ∀ i, 0 < r i
  r_le : ∀ i, r i ≤ D
  c_pos : ∀ j, 0 < c j
  c_le : ∀ j, c j ≤ D
  r_sum : ∑ i, r i = N
  c_sum : ∑ j, c j = N

variable {D : ℕ}
def Valid (B : Margins D) (x : Fin B.I → Fin B.J → ℕ) : Prop :=
  (∀ i, ∑ j, x i j = B.r i) ∧ (∀ j, ∑ i, x i j = B.c j)
def Ω (B : Margins D) :=
  {x : Fin B.I → Fin B.J → Fin (D + 1) // Valid B (fun i j => (x i j).val)}
instance (B : Margins D) : Fintype (Ω B) := by
  unfold Ω
  infer_instance
instance (B : Margins D) : DecidableEq (Ω B) := Classical.decEq _
def cell {B : Margins D} (x : Ω B) (i : Fin B.I) (j : Fin B.J) : ℕ :=
  (x.val i j).val
def n (B : Margins D) : ℝ := B.N
def R (B : Margins D) : ℕ := B.I.choose 2 * B.J.choose 2
def scale (B : Margins D) : ℝ := 4 * (R B : ℝ) / n B

structure Rectangle (B : Margins D) where
  i : Fin B.I
  i' : Fin B.I
  j : Fin B.J
  j' : Fin B.J
  hi : i < i'
  hj : j < j'

def delta {B : Margins D} (a : Rectangle B) (s : Bool)
    (i : Fin B.I) (j : Fin B.J) : ℤ :=
  (if s then 1 else -1) *
    ((if i = a.i ∧ j = a.j ∨ i = a.i' ∧ j = a.j' then 1 else 0) -
     (if i = a.i ∧ j = a.j' ∨ i = a.i' ∧ j = a.j then 1 else 0))
def Legal {B : Margins D} (x : Ω B) (a : Rectangle B) (s : Bool) : Prop :=
  ∀ i j, 0 ≤ (cell x i j : ℤ) + delta a s i j
def Adj {B : Margins D} (x y : Ω B) : Prop :=
  ∃ a : Rectangle B, ∃ s : Bool, Legal x a s ∧
    ∀ i j, (cell y i j : ℤ) = (cell x i j : ℤ) + delta a s i j
def degree {B : Margins D} (x : Ω B) : ℕ :=
  (Finset.univ.filter fun y => Adj x y).card

abbrev Kernel (α : Type*) := α → α → ℝ
section Finite
variable {α : Type*} [Fintype α] [DecidableEq α]
def Prob (μ : α → ℝ) : Prop := (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1
def IsMarkov (H : Kernel α) : Prop := ∀ x, Prob (H x)
def π (_x : α) : ℝ := (Fintype.card α : ℝ)⁻¹
def E (μ f : α → ℝ) : ℝ := ∑ x, μ x * f x
def act (H : Kernel α) (f : α → ℝ) (x : α) : ℝ := E (H x) f
def powK (H : Kernel α) (t : ℕ) : Kernel α := (Matrix.of H) ^ t
def Var (μ h : α → ℝ) : ℝ := E μ (fun x => h x ^ 2) - E μ h ^ 2
def Ent (μ f : α → ℝ) : ℝ :=
  E μ (fun x => f x * Real.log (f x)) - E μ f * Real.log (E μ f)
def Dir (H : Kernel α) (h : α → ℝ) : ℝ :=
  (∑ x, ∑ y, π x * H x y * (h x - h y)^2) / 2
def dist (H : Kernel α) (x : α) (t : ℕ) : ℝ :=
  (∑ y, |powK H t x y - π y|) / 2
def HitExists (H : Kernel α) (ε : ℝ) : Prop :=
  ∀ x, ∃ t, dist H x t ≤ ε
def tHit (H : Kernel α) (x : α) (ε : ℝ) : ℕ :=
  sInf {t | dist H x t ≤ ε}
def tMix (H : Kernel α) (ε : ℝ) : ℕ := Finset.univ.sup (fun x => tHit H x ε)
def meanZeroEigenvalues (H : Kernel α) : Set ℝ :=
  {v | ∃ f : α → ℝ, f ≠ 0 ∧ E π f = 0 ∧ ∀ x, act H f x = v * f x}
def lambdaTwo (H : Kernel α) : ℝ := sSup (meanZeroEigenvalues H)
def tRel (H : Kernel α) : ℝ := (1 - lambdaTwo H)⁻¹
def Density (μ f : α → ℝ) : Prop := (∀ x, 0 ≤ f x) ∧ E μ f = 1
def EqualMass (μ f g : α → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧ E μ f = E μ g
def Φ (δ : ℝ) (f g : α → ℝ) : ℝ := E π f + δ * (Ent π f + Ent π g)
end Finite

def KF (B : Margins D) (F : ℝ) : Kernel (Ω B) := fun x y =>
  if x = y then 1 - (degree x : ℝ) / F else if Adj x y then 1 / F else 0
def K (B : Margins D) := KF B (4 * (R B : ℝ))
def Q (B : Margins D) := KF B (n B ^ 2)
def L (B : Margins D) (F : ℝ) : ℝ := F / n B
def p (B : Margins D) (F : ℝ) : ℝ := n B ^ 2 / F
def q (B : Margins D) (F : ℝ) : ℝ := n B / F
def T {B : Margins D} (x : Ω B) : ℕ :=
  B.N - (Finset.univ.filter fun e : Fin B.I × Fin B.J => 0 < cell x e.1 e.2).card
def W {B : Margins D} (x : Ω B) : ℝ := ∏ i, ∏ j, (cell x i j).factorial
abbrev RowSlot (B : Margins D) := (i : Fin B.I) × Fin (B.r i)
abbrev ColSlot (B : Margins D) := (j : Fin B.J) × Fin (B.c j)
abbrev Matching (B : Margins D) := RowSlot B ≃ ColSlot B
def slotTable {B : Margins D} (σ : Matching B) (i : Fin B.I) (j : Fin B.J) : ℕ :=
  (Finset.univ.filter fun a : Fin (B.r i) => (σ ⟨i,a⟩).1 = j).card
theorem cell_le {B : Margins D} (x : Ω B) (i : Fin B.I) (j : Fin B.J) :
    cell x i j ≤ D := Nat.le_of_lt_succ (x.val i j).isLt

theorem natural_cell_le {B : Margins D} (x : Fin B.I → Fin B.J → ℕ)
    (hx : Valid B x) (i : Fin B.I) (j : Fin B.J) : x i j ≤ D := by
  have h : x i j ≤ ∑ k, x i k := Finset.single_le_sum (fun k _ => Nat.zero_le (x i k)) (Finset.mem_univ j)
  exact h.trans ((hx.1 i) ▸ B.r_le i)

def naturalEquiv (B : Margins D) :
    Ω B ≃ {x : Fin B.I → Fin B.J → ℕ // Valid B x} where
  toFun x := ⟨fun i j => cell x i j, x.property⟩
  invFun x := ⟨fun i j => ⟨x.val i j, Nat.lt_succ_of_le (natural_cell_le x.val x.property i j)⟩, x.property⟩
  left_inv x := by rfl
  right_inv x := by rfl
end DG
