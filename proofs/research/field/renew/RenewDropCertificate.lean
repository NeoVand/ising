import RenewDropEndpoint

/-! Fully finite input to the endpoint pressure enclosure. The mass is
eliminated from both the numerical threshold and the result. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}
open FieldTower FieldGlue.Box WindingBand IsingBand
variable {a : ℝ} {t n m r : ℕ}

theorem pressure_from_shell (hk : 0 < κ) (hn : 5 ≤ n)
    (hs : (n:ℝ)^2 * seamEnvelope (shellEstimate κ r) n ≤ 1/8) :
    0 ≤ base κ 0 n - FieldTower.bulk κ 0 ∧
    base κ 0 n - FieldTower.bulk κ 0 ≤ 6 * seamEnvelope (shellEstimate κ r) n/n := by
  let d := lengthRate hk (le_refl 0) (axis 0)
  have hm : shellEstimate κ r ≤ d := (shell_interval hk r).1
  have hp : 4 ≤ (n:ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
  have shape (x : ℝ) : seamEnvelope x n = 196 * (n:ℝ)^6 * exp ((4-n)*x) := by
    rw [show (4-(n:ℝ))*x = 4*x + -x*n by ring,exp_add,seamEnvelope]
    ring
  have hu : seamEnvelope d n ≤ seamEnvelope (shellEstimate κ r) n := by
    rw [shape,shape]
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hm (sub_nonpos.mpr hp))) (by positivity)
  obtain ⟨hl,hb⟩ := pressure_edge hk hn ((mul_le_mul_of_nonneg_left hu
    (sq_nonneg (n:ℝ))).trans hs)
  exact ⟨hl,hb.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by norm_num)) (Nat.cast_nonneg _))⟩

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.pressure_from_shell
