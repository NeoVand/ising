import RenewDirectionLimit
import RenewFlatUnit
import ZeroPressureGain

/-! Auxiliary pressure and norm comparisons for the field increment.
All inequalities permit a zero lower field. -/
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

theorem pressure_cosh (hk : 0 ≤ κ) (ha : 0 ≤ a) (hab : a ≤ b) :
    log (cosh b / cosh a) ≤ FieldTower.bulk κ b - FieldTower.bulk κ a := by
  apply ge_of_tendsto ((converges κ b).sub (converges κ a))
  filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
  have : NeZero n := ⟨by omega⟩
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hu := finite_gain (n:=n) (t:=n) hk ha hab
  rw [le_div_iff₀ (by positivity)] at hu
  rw [cube_log hn,cube_log hn,←sub_div,le_div_iff₀ (by positivity)]
  linarith only [hu]

theorem pressure_gain_lower (hk : 0 < κ) (ha : 0 ≤ a) (hab : a ≤ b) (hn : 3 ≤ n) :
    base κ b n - base κ a n - 3*log 2/n ≤ FieldTower.bulk κ b - FieldTower.bulk κ a := by
  linarith only [(pressure_surface hk ha hn).1,(pressure_surface hk (ha.trans hab) hn).2]

theorem axial_direction (hk : 0 < κ) (ha : 0 ≤ a) (x : Cubic) :
    lengthRate hk ha (axis 0) * (radius x:ℝ) ≤ lengthRate hk ha x := by
  apply ge_of_tendsto (inverse_length hk ha x)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
  have hp : 0 < C a (cubicK κ) (j • x) 0 := (physicalCorrelation hk ha).pos _
  have hu := log_le_log hp (max_bound hk ha (j • x))
  rw [log_exp,dilate_radius,Int.cast_mul,Int.cast_natCast] at hu
  rw [le_div_iff₀ (by exact_mod_cast hj : 0 < (j:ℝ))]
  linarith only [hu]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.pressure_cosh
#print axioms FieldParity.Local.Zero.pressure_gain_lower
#print axioms FieldParity.Local.Zero.axial_direction
