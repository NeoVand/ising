import ZeroDrop
import CloseDyadic
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open FieldTower
variable {κ c h : ℝ} {r n : ℕ}

theorem Certificate.pressure (C : Certificate κ c r) (hk : 0 < κ) (hh : 0 ≤ h)
    (hn : 2*(r+2) < n) (hu : (n:ℝ)^2 * exp (1 - c*n) ≤ 1/8) :
    0 ≤ base κ h n - FieldTower.bulk κ h ∧
    (1 - exp (-c*n)/2) * (base κ h n - FieldTower.bulk κ h) ≤
      3 * exp (1 - c*n) / n :=
  pressure_ratio C.pos (by omega) hu fun _ hm =>
    C.box_drop hk hh (hn.trans_le hm)

theorem Certificate.enclosure (C : Certificate κ c r) (hk : 0 < κ) (hh : 0 ≤ h)
    (hn : 2*(r+2) < n) (hu : (n:ℝ)^2 * exp (1 - c*n) ≤ 1/8) :
    0 ≤ base κ h n - FieldTower.bulk κ h ∧
    base κ h n - FieldTower.bulk κ h ≤ 6 * exp (1 - c*n) / n :=
  pressure_bound C.pos (by omega) hu fun _ hm =>
    C.box_drop hk hh (hn.trans_le hm)

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.Certificate.pressure
#print axioms FieldParity.Local.Zero.Certificate.enclosure
