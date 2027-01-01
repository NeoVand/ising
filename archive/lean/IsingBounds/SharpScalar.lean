import IsingBounds.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.LinearCombination

/-!
# Rational correction of the scalar loss

The positivity certificates are polynomial identities over the rationals.
No sampled inequalities or floating-point constants enter the proof.
-/
noncomputable section
namespace IsingBounds.Sharp

def correction (x : ℝ) := (51/5:ℝ) * ((7/4)^4-6*(7/4)^2*x^2+x^4)/(x^2+(7/4)^2)^4

private def num (y : ℝ) := (51/5:ℝ) * ((7/4)^4 - 6*(7/4)^2*y + y^2)
private def den (y : ℝ) := (y+(7/4)^2)^4

private theorem small {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 9) :
    0 ≤ (1/2-y/20)*den y + num y := by
  rcases le_total y 6 with h | h
  · have e : (1/2-y/20)*den y + num y =
        5257993/5242880 + 85431/1310720*y + 667487/20480*(y-33/16)^2 +
        y^3*(2141/2560 + (6-y)*(9/80 + (6+y)/20)) := by
      unfold num den
      ring
    rw [e]
    have := sub_nonneg.mpr h
    positivity
  · have e : (1/2-y/20)*den y + num y =
        76967885/262144 + (9-y)*(172026369/1310720 + 2214553/20480*(y-6) +
        58051/2560*(y-6)^2 + 141/80*(y-6)^3 + 1/20*(y-6)^4) := by
      unfold num den
      ring
    rw [e]
    have h6 := sub_nonneg.mpr h
    have h9 := sub_nonneg.mpr hy'
    positivity

private theorem middle {y : ℝ} (hy : 9 ≤ y) :
    0 ≤ (37/1000)*den y + num y := by
  have e : (37/1000)*den y + num y =
      1204627237/65536000 + 262078309/1024000*(y-9) + 5440239/128000*(y-9)^2 +
      7141/4000*(y-9)^3 + 37/1000*(y-9)^4 := by
    unfold num den
    ring
  rw [e]
  have := sub_nonneg.mpr hy
  positivity

private theorem large {y : ℝ} (hy : 289/16 ≤ y) : 0 ≤ num y := by
  have e : num y = 12189/320 + 3621/20*(y-289/16) + 51/5*(y-289/16)^2 := by
    unfold num
    ring
  rw [e]
  have := sub_nonneg.mpr hy
  positivity

private theorem tail {y : ℝ} (hy : 121/4 ≤ y) :
    0 ≤ -(279/100)*den y + y^2 * num y := by
  have e : -(279/100)*den y + y^2 * num y =
      29592806361/6553600 + 21307625037/102400*(y-121/4) +
      262552497/12800*(y-121/4)^2 + 270003/400*(y-121/4)^3 +
      741/100*(y-121/4)^4 := by
    unfold num den
    ring
  rw [e]
  have := sub_nonneg.mpr hy
  positivity

/-- The four elementary lower estimates imply global positivity. -/
theorem nonneg {x A : ℝ} (hx : 0 ≤ x)
    (h0 : x ≤ 3 → 1/2-x^2/20 ≤ A)
    (h1 : 3 ≤ x → x ≤ 17/4 → 37/1000 ≤ A)
    (h2 : 17/4 ≤ x → x ≤ 11/2 → 0 ≤ A)
    (h3 : 11/2 ≤ x → -(279/100) ≤ x^4*A) : 0 ≤ A + correction x := by
  have hp : 0 < den (x^2) := by unfold den; positivity
  have e : correction x = num (x^2) / den (x^2) := by
    unfold correction num den
    ring
  rw [e, ← mul_div_cancel_right₀ A hp.ne', ← add_div]
  apply div_nonneg _ hp.le
  rcases le_total x 3 with h | h
  · exact (small (sq_nonneg x) (by nlinarith)).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right (h0 h) hp.le) _)
  rcases le_total x (17/4) with h' | h'
  · exact (middle (show 9 ≤ x^2 by nlinarith)).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right (h1 h h') hp.le) _)
  rcases le_total x (11/2) with hh | hh
  · exact add_nonneg (mul_nonneg (h2 h' hh) hp.le) (large (by nlinarith))
  have hx' : 0 < x := by linarith
  apply nonneg_of_mul_nonneg_right _ (show 0 < x^4 by positivity)
  linarith only [tail (show 121/4 ≤ x^2 by nlinarith),
    mul_le_mul_of_nonneg_right (h3 hh) hp.le]


open Real

/-- Use the distance to π to bound the negative lobe of the cosine. -/
private theorem middle_bound {x I J : ℝ} (hI : 0 ≤ I) (hJ : 0 ≤ J)
    (hJI : x^2*J ≤ I) (hL : (138/100)/(x^2+8) ≤ I)
    (hx : 3 ≤ x) (hx' : x ≤ 17/4) :
    37/1000 ≤ (1-cos x)*I + 2*x*sin x*J := by
  have hp : 0 ≤ x := by linarith
  have hc : cos x ≤ -(3/8) := by
    have hl : -(111/100) ≤ π-x := by linarith [pi_gt_d2]
    have hu : π-x ≤ 111/100 := by linarith [pi_lt_four]
    have he := one_sub_sq_div_two_le_cos (x := π-x)
    rw [cos_pi_sub] at he
    nlinarith only [he, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  have hs : -(2/3)*I ≤ 2*x*sin x*J := by
    linarith only [hJI, mul_nonneg (sub_nonneg.mpr hx) (mul_nonneg hp hJ),
      mul_le_mul_of_nonneg_right (neg_one_le_sin x) (mul_nonneg hp hJ)]
  have hlow : 17/24 * ((138/100)/(x^2+8)) ≥ 37/1000 := by
    rw [← mul_div_assoc, ge_iff_le, le_div_iff₀ (by positivity)]
    nlinarith
  linarith only [hs, hL, hlow, mul_le_mul_of_nonneg_right hc hI]

/-- On this arc x(2π-x) ≥ 4, so the half-angle tangent controls
the sine term even at its worst possible coefficient. -/
private theorem large_bound {x I J : ℝ} (hJ : 0 ≤ J) (hJI : x^2*J ≤ I)
    (hx : 17/4 ≤ x) (hx' : x ≤ 11/2) :
    0 ≤ (1-cos x)*I + 2*x*sin x*J := by
  have hp : 0 ≤ x := by linarith
  let u := π-x/2
  have hu : 0 ≤ u := by dsimp [u]; linarith [pi_gt_d2]
  have hv : u < π/2 := by dsimp [u]; linarith [pi_lt_four]
  have hc : 0 < cos u := cos_pos_of_mem_Ioo ⟨by linarith, hv⟩
  have ht := le_tan hu hv
  rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
  have hu2 : 2 ≤ x*u := by
    dsimp [u]
    nlinarith only [hx', mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx'),
      mul_le_mul_of_nonneg_right pi_gt_d2.le hp]
  have hj : 0 ≤ x*sin u - 2*cos u := by
    linarith only [mul_le_mul_of_nonneg_right hu2 hc.le, mul_le_mul_of_nonneg_left ht hp]
  have ha : 0 ≤ x*(1-cos x) + 2*sin x := by
    have hs := sin_nonneg_of_nonneg_of_le_pi hu (by linarith)
    have he : x = 2*π - 2*u := by dsimp [u]; ring
    rw [show cos x = cos (2*u) by rw [he, cos_two_pi_sub],
      show sin x = -sin (2*u) by rw [he, sin_two_pi_sub], cos_two_mul_eq_one_sub, sin_two_mul]
    linarith only [mul_nonneg hs hj]
  linarith only [mul_nonneg (sub_nonneg.mpr (cos_le_one x)) (sub_nonneg.mpr hJI),
    mul_nonneg ha (mul_nonneg hp hJ)]

/-- A sum of two squares controls every remaining oscillation. -/
private theorem tail_bound {x I J : ℝ} (hJ : 0 ≤ J) (hJI : x^2*J ≤ I)
    (hU : x^2*I ≤ 139/100) :
    -(279/100) ≤ x^4*((1-cos x)*I + 2*x*sin x*J) := by
  have hc : 0 ≤ x^2*(1-cos x)+2 := by
    have := sub_nonneg.mpr (cos_le_one x)
    positivity
  have hs : 0 ≤ x^2*(1-cos x)+2*x*sin x+2 := by
    linarith only [sq_nonneg (x*sin x + 2), sq_nonneg (x*(1-cos x)),
      congrArg (fun t : ℝ => x^2*t) (sin_sq_add_cos_sq x)]
  have hl : 0 ≤ x^2*((1-cos x)*I + 2*x*sin x*J) + 2*I := by
    linarith only [mul_nonneg hc (sub_nonneg.mpr hJI), mul_nonneg hs (mul_nonneg (sq_nonneg x) hJ)]
  linarith only [hU, mul_nonneg (sq_nonneg x) hl]

/-- Only a local estimate on [0,3] is required in addition to the
moment bounds on the two integrals. -/
theorem integral_nonneg {x I J : ℝ} (hx : 0 ≤ x)
    (hI : 0 ≤ I) (hJ : 0 ≤ J) (hJI : x^2*J ≤ I)
    (hU : x^2*I ≤ 139/100) (hL : (138/100)/(x^2+8) ≤ I)
    (h0 : x ≤ 3 → 1/2-x^2/20 ≤ (1-cos x)*I + 2*x*sin x*J) :
    0 ≤ (1-cos x)*I + 2*x*sin x*J + correction x :=
  nonneg hx h0 (middle_bound hI hJ hJI hL) (large_bound hJ hJI)
    (fun _ => tail_bound hJ hJI hU)

end IsingBounds.Sharp
