import RenewDirectionEstimate
import SlabTorusLimit

/-! The thermodynamic pressure increment controls the directional
inverse correlation length and every off-diagonal connected two-point
function. This includes a lower field of zero even when the rate there
vanishes. No decay, differentiability or symmetry breaking assumptions
are made. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}
variable {V E : Type} [DecidableEq V]
variable {a d : ℝ} {x : Cubic}
open FieldGlue.Box FieldTower
open scoped Fin.CommRing
variable {n R : ℕ}

theorem pressure_covariance (hk : 0 < κ) (ha : 0 ≤ a) (hab : a ≤ b) (hx : x ≠ 0) :
    C b (cubicK κ) x 0 ≤ exp (((taxicab x).toNat+1:ℝ) *
      (FieldTower.bulk κ a - FieldTower.bulk κ b))^2 * C a (cubicK κ) x 0 :=
  pressure_cov_of_limit hk ha hab hx (fun _ hh => torusC_limit hk hh x)

theorem pressure_increment (hk : 0 < κ) (ha : 0 ≤ a) (hab : a ≤ b) (x : Cubic) :
    lengthRate hk ha x + ((taxicab x).toNat:ℝ) * 2 *
      (FieldTower.bulk κ b - FieldTower.bulk κ a) ≤ lengthRate hk (ha.trans hab) x :=
  pressure_increment_of_limit hk ha hab x (fun _ hh z => torusC_limit hk hh z)

theorem shell_and_pressure (hk : 0 < κ) (hh : 0 ≤ h) (x : Cubic)
    (r : ℕ) (hn : 3 ≤ n) :
    shellEstimate κ r * (radius x:ℝ) + ((taxicab x).toNat:ℝ) * 2 *
      (base κ h n - base κ 0 n - 3*log 2/n) ≤ lengthRate hk hh x := by
  apply le_trans _ (pressure_increment hk (le_refl 0) hh x)
  have hp : 0 ≤ (radius x:ℝ) := by
    exact_mod_cast (abs_nonneg (x 0)).trans (show |x 0| ≤ radius x from le_max_left _ _)
  exact add_le_add ((mul_le_mul_of_nonneg_right (shell_interval hk r).1 hp).trans
    (axial_direction hk (le_refl 0) x)) (mul_le_mul_of_nonneg_left
      (pressure_gain_lower hk (le_refl 0) hh hn) (by positivity))

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.pressure_covariance
#print axioms FieldParity.Local.Zero.pressure_increment
#print axioms FieldParity.Local.Zero.shell_and_pressure
