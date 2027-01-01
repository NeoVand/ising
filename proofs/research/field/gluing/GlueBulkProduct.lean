import GlueBulkProductShift
import GlueBulkProductLimit

/-! Translation-invariant bulk correlation inequalities on the cubic
lattice, in the form needed for the subadditive inverse length. -/
noncomputable section
namespace FieldParity.Local
open IsingWind.Flat
variable {κ h : ℝ}

theorem bulk_displace (κ h : ℝ) (x y : Cubic) :
    C h (cubicK κ) (x+y) y = C h (cubicK κ) x 0 := by
  simpa only [zero_add] using bulk_translate κ h x 0 y

theorem bulk_super (hk : 0 ≤ κ) (hh : 0 ≤ h) (x y : Cubic) :
    C h (cubicK κ) x 0 * C h (cubicK κ) y 0 ≤
      C h (cubicK κ) (x+y) 0 * C h (cubicK κ) 0 0 := by
  have hv : C h (cubicK κ) y y = C h (cubicK κ) 0 0 := by
    simpa only [zero_add] using bulk_translate κ h 0 0 y
  have ht := bulk_three (cubic_pos hk) hh (x+y) y 0
  rwa [bulk_displace,hv] at ht

theorem bulk_product (hk : 0 ≤ κ) (hh : 0 ≤ h) (x y : Cubic) :
    C h (cubicK κ) x 0 * C h (cubicK κ) y 0 ≤ C h (cubicK κ) (x+y) 0 := by
  have ht := bulk_three_weak (cubic_pos hk) hh (x+y) y 0
  rwa [bulk_displace] at ht

end FieldParity.Local
#print axioms FieldParity.Local.bulk_displace
#print axioms FieldParity.Local.bulk_super
#print axioms FieldParity.Local.bulk_product

