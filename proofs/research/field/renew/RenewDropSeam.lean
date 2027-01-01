import RenewSharp
import ZeroOpposite
import ZeroPressure

/-! For a fixed shell test, charge an odd winding to opposite planes.
The extra factor of plane area, bounded by four times the axial length
squared, costs an arbitrarily small amount of exponential rate. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}
open FieldTower FieldGlue.Box WindingBand IsingBand
variable {a : ℝ} {t n m r : ℕ}

theorem seam_fast [NeZero t] [NeZero n] [NeZero m]
    (hk : 0 ≤ κ) (hb : 0 ≤ b) (hf : fast κ b r)
    (ht : 2*(r+2) < t) (hn : 2*(r+2) < n) (hm : 2*(r+2) < m)
    (hs : (n:ℝ)*m ≤ 4*(t:ℝ)^2)
    (he : 4*exp (b*(2*r+5)) * (t:ℝ)^2 * exp (-b*t) ≤ exp (-a*t)) (w : Plane n m) :
    0 ≤ 1 - (lattice t w κ 0).coverZ (FieldGlue.Box.cut t n m) / (lattice t w κ 0).Z^2 ∧
    (t:ℝ) * (1 - (lattice t w κ 0).coverZ (FieldGlue.Box.cut t n m) /
      (lattice t w κ 0).Z^2) ≤ t * ((n:ℝ)*m) * exp (1 - a*t) := by
  constructor
  · rw [FieldGlue.seam_event]
    exact sum_nonneg fun z _ => mul_nonneg (FieldGlue.nonneg _ (fun _ => hk)
      (fun _ => le_rfl) z) (ite_nonneg zero_le_one le_rfl)
  rw [mul_assoc (t:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (opposite hk hb hf ht hn hm w).trans
  rw [← exp_nat_mul,mul_comm (t:ℝ) (-b),sq,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ 4*(t:ℝ)^2 * (exp (b*(2*r+5)) * exp (-b*t)) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = 4*exp (b*(2*r+5)) * (t:ℝ)^2 * exp (-b*t) := by ring
    _ ≤ exp (-a*t) := he
    _ ≤ exp (1-a*t) := exp_le_exp.mpr (by linarith)

theorem pressure_small (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^2 * exp (1-a*n) ≤ 1/8 := by
  filter_upwards [IsingTower.absorb (C:=8*exp 1) ha 2] with n hn
  simp only [IsingTower.scale,neg_zero,zero_mul,exp_zero] at hn
  rw [show 1-a*(n:ℝ) = 1 + -a*n by ring, exp_add]
  linarith only [hn]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.seam_fast
#print axioms FieldParity.Local.Zero.pressure_small
