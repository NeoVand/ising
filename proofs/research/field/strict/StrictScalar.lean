import StrictBlocks

/-! Constants for the deletion recursion. -/
open Spin Real
noncomputable section
namespace DiagonalStrict
variable {p u z : ℝ} (hr : Regime p u z)

def step (u z : ℝ) := 7*z*u*(1+u)^3

theorem step_pos (hu : 0 < u) (hz : 0 < z) : 0 < step u z := by
  unfold step
  positivity

include hr

theorem lead_tiny : 144 * 28^2 * lead p u z * (1+u)^12 < 1 := by
  have hu := hr.interaction
  have hz := hr.occupied
  have hl := lead_positive hr
  have ht : 28*u*(1+u)^6 ≤ radius u - 1 := by
    have hb : 0 ≤ 168*u^2+1820*u^3+8400*u^4+21084*u^5+28504*u^6+16356*u^7 := by positivity
    unfold radius
    linarith only [hb]
  have hp := sub_nonneg.mpr hr.prob
  have hm : 28 * lead p u z * (1+u)^6 ≤ δ p u z := by
    unfold δ lead
    rw [small_formula]
    linarith only [hr.lower,
      mul_le_mul_of_nonneg_left ht (show 0 ≤ (1-p)*z by positivity),
      show 0 ≤ p*((1-p)*z)*(28*u*(1+u)^6) from
        mul_nonneg (mul_nonneg hr.nonneg (by positivity)) (by positivity)]
  apply lt_of_mul_lt_mul_right _ hl.le
  linarith only [(budget hr).2.1,pow_le_pow_left₀ (by positivity) hm 2]

theorem step_tiny (hz : z ≤ 1) :
    z*u*(1+u)^12 ≤ 1/100 ∧ step u z ^ 3 < (lead p u z / 2)^2 := by
  have hu := hr.interaction
  have hz' := hr.occupied
  have hp := sub_nonneg.mpr hr.prob
  have hh : 1/2 ≤ 1-p := by
    linarith [hr.lower,mul_le_of_le_one_right hp hz]
  have he : z*u ≤ 4*lead p u z := by
    unfold lead
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hh 2)
      (mul_pos hz' hu).le]
  have ht := lead_tiny hr
  refine ⟨by linarith only [ht,mul_le_mul_of_nonneg_right he (show 0 ≤ (1+u)^12 by positivity)],?_⟩
  have hl := lead_positive hr
  have hb : step u z ≤ 28*lead p u z*(1+u)^3 := by
    unfold step
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (1+u)^3 by positivity)]
  refine (pow_le_pow_left₀ (step_pos hu hz').le hb 3).trans_lt ?_
  have ha := pow_le_pow_right₀ (by linarith : 1 ≤ 1+u) (show 9 ≤ 12 by decide)
  have hq : 144 * 28^2 * lead p u z * (1+u)^9 < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left ha (by positivity)) ht
  linarith only [mul_lt_mul_of_pos_right hq (pow_pos hl 2), pow_pos hl 2]

end DiagonalStrict
#print axioms DiagonalStrict.lead_tiny
#print axioms DiagonalStrict.step_tiny
