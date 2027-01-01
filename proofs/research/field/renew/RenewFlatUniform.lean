import RenewFlatRate

/-! The nth root of the periodic pressure error tends to the
exponential of minus the axial mass uniformly on the entire open
positive axis. The mass itself can be arbitrarily large on this set. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}
open FieldTower FieldGlue.Box WindingBand IsingBand
variable {a : ℝ} {t n m r : ℕ}

theorem exp_compare {x y : ℝ} (hx : 0 ≤ x) :
    (exp (-x) - exp (-y)) * (1+x) ≤ |x-y| := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (x-y)) (exp_pos (-x)).le
  rw [←exp_add,show -x+(x-y) = -y by ring] at h
  have he : exp (-x) * (1+x) ≤ 1 := by
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one,add_comm]
    exact add_one_le_exp _
  calc
    _ ≤ (exp (-x) * (y-x)) * (1+x) :=
      mul_le_mul_of_nonneg_right (by linarith only [h]) (by positivity)
    _ ≤ (exp (-x) * |x-y|) * (1+x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans_eq (abs_sub_comm y x)) (exp_pos _).le) (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right he (abs_nonneg (x-y))]

theorem exp_compare_abs {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |exp (-x) - exp (-y)| * (1+y) ≤ 2 * |x-y| := by
  have he : |exp (-x) - exp (-y)| ≤ 1 := by
    rw [abs_le]
    have h₁ := exp_le_one_iff.mpr (neg_nonpos.mpr hx)
    have h₂ := exp_le_one_iff.mpr (neg_nonpos.mpr hy)
    constructor <;> linarith only [h₁,h₂,exp_pos (-x),exp_pos (-y)]
  rw [←abs_of_nonneg (by positivity : 0 ≤ 1+y),← abs_mul,abs_le]
  constructor
  · have h := exp_compare (y:=x) hy
    rw [abs_sub_comm] at h
    linarith only [h,abs_nonneg (x-y)]
  have h := (le_abs_self ((exp (-x) - exp (-y)) * (y-x)))
  rw [abs_mul,abs_sub_comm y x] at h
  linarith only [h,mul_le_mul_of_nonneg_right he (abs_nonneg (x-y)),exp_compare (y:=y) hx]

theorem pressure_root_uniform :
    TendstoUniformly (fun (n : ℕ) (k : Set.Ioi (0:ℝ)) =>
      (base k.val 0 n - FieldTower.bulk k.val 0) ^ (1/(n:ℝ)))
      (fun k => exp (-axisMass k)) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop (2*(2*(0+1)+1):ℕ),
    rate_relative (show 0 < ε/4 by positivity)] with n hn h
  intro k
  have hk := k.property
  have hd : 0 ≤ axisMass k := by simpa [axisMass] using length_lower hk (le_refl 0) (axis 0)
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq := pressure_floor hk hn
  have hs := lt_of_lt_of_le (by positivity) hq
  have hz : (base k.val 0 n - FieldTower.bulk k.val 0) ^ (1/(n:ℝ)) =
      exp (-cubeRate k.val n) := by
    rw [Real.rpow_def_of_pos hs,cubeRate]
    congr 1
    ring
  rw [Real.dist_eq,abs_sub_comm,hz]
  apply (mul_lt_mul_iff_left₀ (show 0 < 1+axisMass k by positivity)).mp
  apply lt_of_le_of_lt (exp_compare_abs (rate_log_interval hk hn).1 hd)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h hk) (by norm_num : (0:ℝ) ≤ 2))
  unfold axisMass at *
  linarith only [mul_pos hε (show 0 < 1 + lengthRate hk (le_refl 0) (axis 0)
    from add_pos_of_pos_of_nonneg zero_lt_one hd)]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.pressure_root_uniform
