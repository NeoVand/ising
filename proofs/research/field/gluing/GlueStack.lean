import GlueDouble
import GlueShift
/-! Splitting a doubled shifted layer into two sheets reproduces the
field factors and exchanges precisely the target spins of seam edges. -/
noncomputable section
namespace FieldGlue.Box
open Finset IsingCover WindingBand
variable {t r s : ℕ} [NeZero t] [NeZero r] [NeZero s]

def unpack (t : ℕ) (w : Plane r s) : Spin (Pt (t+t) r s) ≃ Pair (Pt t r s) :=
  ((doubling t w).symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

omit [NeZero t] in
theorem split_prod (F : Pt (t+t) r s → ℝ) (w : Plane r s) :
    (∏ p, F p) = ∏ p : Pt t r s, F (L p) * F (R w p) := by
  rw [← Equiv.prod_comp (doubling t w),Fintype.prod_sum_type,prod_mul_distrib]
  rfl

theorem weight_double (k h : ℝ) (w : Plane r s) (z : Spin (Pt (t+t) r s)) :
    (lattice (t+t) (w+w) k h).weight z =
      (lattice t w k h).coverWeight (cut t r s) (unpack t w z) := by
  rw [Graph.weight,Graph.coverWeight,Graph.pairFields,split_prod _ w]
  apply congrArg₂ (· * ·)
  · rfl
  rw [Fintype.prod_prod_type,Fintype.prod_prod_type (α₁ := Pt t r s),split_prod _ w]
  refine prod_congr rfl fun p _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  change interaction k (z (L p)) (z (advance (w+w) (L p) i)) *
    interaction k (z (R w p)) (z (advance (w+w) (R w p) i)) =
    edge k (cut t r s (p,i)) (z (L p)) (z (R w p))
      (z (L (advance w p i))) (z (R w (advance w p i)))
  rw [advanceL,advanceR,edge]
  cases cut t r s (p,i) <;> rfl

theorem cover_eq (k h : ℝ) (w : Plane r s) :
    (lattice t w k h).coverZ (cut t r s) = (lattice (2*t) (w+w) k h).Z := by
  have e : (lattice (t+t) (w+w) k h).Z = (lattice t w k h).coverZ (cut t r s) :=
    Fintype.sum_equiv (unpack t w) _ _ (weight_double k h w)
  have eqn {u v : ℕ} [NeZero u] [NeZero v] (he : u = v) :
      (lattice u (w+w) k h).Z = (lattice v (w+w) k h).Z := by
    subst v
    rfl
  exact e.symm.trans (eqn (two_mul t).symm)

theorem square_deficit (hn : 3 ≤ r) (k h : ℝ) (w : Plane r r) :
    1 - (lattice t w k h).coverZ (cut t r r) / (lattice t w k h).Z^2 =
      deficit k h t w := by
  rw [cover_eq,shift_Z hn,shift_Z hn,deficit]

end FieldGlue.Box
#print axioms FieldGlue.Box.split_prod
#print axioms FieldGlue.Box.weight_double
#print axioms FieldGlue.Box.cover_eq
#print axioms FieldGlue.Box.square_deficit

