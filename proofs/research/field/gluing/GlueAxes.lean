import GlueLattice

/-! Exchange axes of unshifted boxes by relabelling each site. -/
noncomputable section
namespace FieldGlue.Box
open Finset IsingCover
variable {t r s : ℕ} [NeZero t] [NeZero r] [NeZero s]

def plain (t r s : ℕ) [NeZero t] [NeZero r] [NeZero s] (k h : ℝ) :=
  (lattice t (0:Plane r s) k h).Z

def bonds (k : ℝ) (z : Spin (Pt t r s)) (p : Pt t r s) :=
  ∏ i, interaction k (z p) (z (advance 0 p i))

theorem relabel {u v w : ℕ} [NeZero u] [NeZero v] [NeZero w]
    (e : Pt t r s ≃ Pt u v w) (k h : ℝ)
    (hb : ∀ (z : Spin (Pt u v w)) p, bonds k (z ∘ e) p = bonds k z (e p)) :
    plain t r s k h = plain u v w k h := by
  symm
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl Bool)) _ _ (fun z => ?_)
  change (lattice u (0:Plane v w) k h).weight z =
    (lattice t (0:Plane r s) k h).weight (z ∘ e)
  rw [Graph.weight,Graph.weight,Fintype.prod_prod_type (α₁ := Pt u v w),
    Fintype.prod_prod_type (α₁ := Pt t r s)]
  symm
  exact congrArg₂ (· * ·) (Fintype.prod_equiv e _ _ (fun _ => rfl))
    (Fintype.prod_equiv e _ _ (hb z))

def sw01 (t r s : ℕ) : Pt t r s ≃ Pt r t s where
  toFun p := (p.2.1,p.1,p.2.2)
  invFun p := (p.2.1,p.1,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def sw02 (t r s : ℕ) : Pt t r s ≃ Pt s r t where
  toFun p := (p.2.2,p.2.1,p.1)
  invFun p := (p.2.2,p.2.1,p.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem axes01 (k h : ℝ) : plain t r s k h = plain r t s k h := by
  apply relabel (sw01 t r s)
  rintro z ⟨i,j,l⟩
  simp [bonds,Fin.prod_univ_three,advance,sw01]
  left
  ring

theorem axes02 (k h : ℝ) : plain t r s k h = plain s r t k h := by
  apply relabel (sw02 t r s)
  rintro z ⟨i,j,l⟩
  simp [bonds,Fin.prod_univ_three,advance,sw02]
  ring

end FieldGlue.Box
#print axioms FieldGlue.Box.relabel
#print axioms FieldGlue.Box.axes01
#print axioms FieldGlue.Box.axes02

