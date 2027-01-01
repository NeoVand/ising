import ZeroWorld
import RenewShift

/-! The zero-field geometry on the very same displaced cubic graph
as the transfer-matrix calculation. Radii below half the shortest
period have unique displacements, for every seam shift. -/
noncomputable section
namespace FieldParity.Local.Zero
open FieldGlue.Box TilePressure IsingWind.Flat
variable {t r s : ℕ} [NeZero t] [NeZero r] [NeZero s]

theorem advance_inj (w : Plane r s) (ht : 2 < t) (hr : 2 < r) (hs : 2 < s)
    (x : Pt t r s) : Function.Injective (advance w x) := by
  intro i j he
  have hm : torusMove w x (axis i) = torusMove w x (axis j) := by
    rw [move_axis,move_axis,he]
  have h := move_inj (L:=1) w x ht hr hs (World.unit i) (World.unit j) hm
  by_contra hn
  have hi := congrFun h i
  simp [axis,hn] at hi

def periodic (κ : ℝ) (w : Plane r s)
    (ht : 2 < t) (hr : 2 < r) (hs : 2 < s) :
    World (lattice t w κ 0) κ where
  go x y u := torusMove w x u = y
  zero x := move_zero w x
  rev := by
    intro x y u hu
    change torusMove w x u = y at hu
    rw [← hu,move_add,add_neg_cancel,move_zero]
  add := by
    intro x y z u v hu hv
    change torusMove w x u = y at hu
    rw [← move_add,hu]
    exact hv
  unique := by
    intro x y z u hy hz
    exact hy.symm.trans hz
  live i _ := ⟨rfl,i.2,move_axis w i.1 i.2⟩
  edges := by
    intro x y j hk hj
    change torusMove w x (axis j) = y at hj
    rw [move_axis] at hj
    refine ⟨(x,j),⟨hk,rfl,hj⟩,?_⟩
    rintro ⟨v,l⟩ ⟨_,hv,hl⟩
    change v = x at hv
    change advance w v l = y at hl
    subst v
    exact Prod.ext rfl (advance_inj w ht hr hs x (hl.trans hj.symm))

theorem periodic_clear (κ : ℝ) (w : Plane r s) {R : ℕ}
    (ht : 2*R < t) (hr : 2*R < r) (hs : 2*R < s)
    (ht' : 2 < t) (hr' : 2 < r) (hs' : 2 < s) :
    (periodic κ w ht' hr' hs').clear R := by
  intro x y u v hu hv h₁ h₂
  exact move_inj w x ht hr hs hu hv (h₁.trans h₂.symm)

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.advance_inj
#print axioms FieldParity.Local.Zero.periodic
#print axioms FieldParity.Local.Zero.periodic_clear

