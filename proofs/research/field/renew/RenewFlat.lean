import RenewFlatUnit

/-! A uniform global exponential enclosure. The surface estimate
also saves one power of n in the universal polynomial. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}
open FieldTower FieldGlue.Box WindingBand IsingBand
variable {a : ℝ} {t n m r : ℕ}

theorem pressure_flat7 (hk : 0 < κ) (hn : 5 ≤ n) :
    0 ≤ base κ 0 n - FieldTower.bulk κ 0 ∧
    base κ 0 n - FieldTower.bulk κ 0 ≤ 4704 * (n:ℝ)^7 *
      exp ((4-(n:ℝ))*lengthRate hk (le_refl 0) (axis 0)) := by
  let d := lengthRate hk (le_refl 0) (axis 0)
  have hp : 5 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht : 0 < (n:ℝ) := by linarith
  have he : 4704 * (n:ℝ)^7 * exp ((4-(n:ℝ))*d) =
      24 * (n:ℝ)^2 * seamEnvelope d n / n := by
    rw [show (4-(n:ℝ))*d = 4*d + -d*n by ring,exp_add,seamEnvelope,
      eq_div_iff ht.ne']
    ring
  rw [he]
  by_cases hs : (n:ℝ)^2 * seamEnvelope d n ≤ 1/8
  · obtain ⟨hl,hb⟩ := pressure_edge hk hn hs
    refine ⟨hl,hb.trans (div_le_div_of_nonneg_right ?_ ht.le)⟩
    exact mul_le_mul_of_nonneg_right (by nlinarith)
      (show 0 ≤ seamEnvelope d n by unfold seamEnvelope; positivity)
  obtain ⟨hl,hb⟩ := pressure_surface hk (le_refl 0) (show 3 ≤ n by omega)
  refine ⟨hl,hb.trans (div_le_div_of_nonneg_right ?_ ht.le)⟩
  linarith only [lt_of_not_ge hs,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem pressure_flat (hk : 0 < κ) (hn : 5 ≤ n) :
    0 ≤ FieldTower.base κ 0 n - FieldTower.bulk κ 0 ∧
    FieldTower.base κ 0 n - FieldTower.bulk κ 0 ≤ 1568 * (n:ℝ)^8 *
      exp ((4-(n:ℝ))*lengthRate hk (le_refl 0) (axis 0)) := by
  obtain ⟨hl,hb⟩ := pressure_flat7 hk hn
  refine ⟨hl,hb.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)⟩
  have hp : 5 ≤ (n:ℝ) := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_right (show 3 ≤ (n:ℝ) by linarith)
    (by positivity : 0 ≤ (n:ℝ)^7)]

theorem pressure_flat_shell (hk : 0 < κ) (hn : 5 ≤ n) (r : ℕ) :
    0 ≤ base κ 0 n - FieldTower.bulk κ 0 ∧
    base κ 0 n - FieldTower.bulk κ 0 ≤ 4704 * (n:ℝ)^7 *
      exp ((4-(n:ℝ))*shellEstimate κ r) := by
  obtain ⟨hl,hb⟩ := pressure_flat7 hk hn
  have hp : 4 ≤ (n:ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
  exact ⟨hl,hb.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (shell_interval hk r).1
      (sub_nonpos.mpr hp))) (by positivity))⟩

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.pressure_flat7
#print axioms FieldParity.Local.Zero.pressure_flat
#print axioms FieldParity.Local.Zero.pressure_flat_shell
