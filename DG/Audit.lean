import DG.Spec
import DG.Main
noncomputable section
#check DG.MainStatement
#check DG.naturalEquiv
example (D : ℕ) (B : DG.Margins D) : Fintype (DG.Ω B) := inferInstance
#print axioms DG.naturalEquiv
#print axioms DG.K
#print axioms DG.MainStatement
#check (DG.main : DG.MainStatement)
example : DG.MainStatement := DG.main
#check @DG.B4.P_eq_K
#print axioms DG.main
#print axioms DG.B4.P_eq_K
