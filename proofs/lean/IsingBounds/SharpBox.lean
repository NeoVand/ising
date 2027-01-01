import IsingBounds.SharpSum
import IsingBounds.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Fourier deficit for a finite partition polynomial

The real factorization stored in a box extends to a complex polynomial
identity. Evaluating it on a circle recovers the Fourier series of the
logarithm of the modulus. Nonnegative activities then give the required
minimum for the signed series.
-/

open Finset Polynomial
noncomputable section

namespace IsingBounds.Sharp

private def ray (r x : ℝ) : ℂ := (r:ℂ) * Complex.exp ((x:ℂ)*Complex.I)

private lemma ray_norm {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : ‖ray r x‖ = r := by
  rw [ray, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma ray_ne {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) (x : ℝ) :
    ‖1 - ray r x‖ ≠ 0 := by
  apply norm_ne_zero_iff.mpr
  intro he
  have h := ray_norm hr x
  rw [← sub_eq_zero.mp he, norm_one] at h
  exact h1.ne h.symm

private lemma realFactor (b : Box) (z : ℂ) :
    ((partitionPoly b.activity).eval z)^2 =
      ∏ i, (1 - 2*z*(Real.cos (b.angle i) : ℂ) + z^2) := by
  let poly : ℂ[X] := ∏ i, (1 - 2*X*C (Real.cos (b.angle i) : ℂ) + X^2)
  have hp : ∀ t : ℂ, poly.eval t =
      ∏ i, (1 - 2*t*(Real.cos (b.angle i) : ℂ) + t^2) := by
    intro t
    simp [poly, eval_prod]
  have e : (partitionPoly b.activity)^2 = poly := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_
    rintro _ ⟨t,rfl⟩
    change ((partitionPoly b.activity)^2).eval (t:ℂ) = _
    rw [eval_pow, partitionPoly_real, hp]
    have h := congrArg Complex.ofReal (b.circle t)
    push_cast at h
    simpa only [Complex.ofReal_cos] using h
  rw [← eval_pow, e, hp]

private lemma splitFactor (r x θ : ℝ) :
    1 - 2*ray r x*(Real.cos θ : ℂ) + ray r x ^ 2 =
      (1 - ray r (x+θ)) * (1 - ray r (x-θ)) := by
  unfold ray
  rw [Complex.ofReal_add, Complex.ofReal_sub, add_mul, sub_mul (x:ℂ) (θ:ℂ), Complex.exp_add,
    Complex.exp_sub, Complex.ofReal_cos, Complex.cos, neg_mul, Complex.exp_neg]
  have h := Complex.exp_ne_zero ((θ:ℂ)*Complex.I)
  field_simp
  ring

private lemma rayLog {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) (x : ℝ) :
    HasSum (fun j : ℕ => r^j * Real.cos ((j:ℝ)*x) / (j:ℝ))
      (-Real.log ‖1-ray r x‖) := by
  have h := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log
    (show ‖ray r x‖ < 1 by rw [ray_norm hr]; exact h1))
  rw [Complex.neg_re, Complex.log_re] at h
  refine h.congr_fun fun j => ?_
  rw [Complex.div_natCast_re, ray, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
    ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.exp_ofReal_mul_I_re]

private lemma pairLog {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) (x θ : ℝ) :
    HasSum (fun j : ℕ =>
      Real.cos ((j:ℝ)*θ) * r^j / (j:ℝ) * Real.cos ((j:ℝ)*x))
      (-Real.log ‖(1-ray r (x+θ))*(1-ray r (x-θ))‖/2) := by
  rw [norm_mul, Real.log_mul (ray_ne hr h1 _) (ray_ne hr h1 _), neg_add]
  refine (((rayLog hr h1 (x+θ)).add (rayLog hr h1 (x-θ))).div_const 2).congr_fun ?_
  intro j
  rw [mul_add, mul_sub, ← add_div, ← mul_add, add_comm (Real.cos _) (Real.cos _), ← Real.two_mul_cos_mul_cos]
  ring

private lemma logModulus (b : Box) {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) (x : ℝ) :
    0 < ‖(partitionPoly b.activity).eval (ray r x)‖ ∧
    HasSum (fun j : ℕ => coeff b.G r j * Real.cos ((j:ℝ)*x))
      (-Real.log ‖(partitionPoly b.activity).eval (ray r x)‖ / b.size) := by
  let g := fun i => (1-ray r (x+b.angle i))*(1-ray r (x-b.angle i))
  have hprod : ((partitionPoly b.activity).eval (ray r x))^2 = ∏ i, g i := by
    simp only [realFactor, splitFactor, g]
  have hne : ∀ i ∈ univ, ‖g i‖ ≠ 0 := by
    intro i _
    rw [show g i = _ from rfl, norm_mul]
    exact mul_ne_zero (ray_ne hr h1 _) (ray_ne hr h1 _)
  constructor
  · apply norm_pos_iff.mpr
    intro hz
    have hnm := congrArg norm hprod
    rw [hz, zero_pow (by decide : 2 ≠ 0), norm_zero, norm_prod] at hnm
    exact prod_ne_zero_iff.mpr hne hnm.symm
  have he := congrArg (fun z : ℂ => Real.log ‖z‖) hprod
  rw [norm_pow, norm_prod, Real.log_pow, Real.log_prod hne] at he
  have hs := hasSum_sum (s := univ)
    (f := fun i (j : ℕ) =>
      Real.cos ((j:ℝ)*b.angle i) * r^j / (j:ℝ) * Real.cos ((j:ℝ)*x))
    (a := fun i => -Real.log ‖g i‖ /2)
    (fun i _ => pairLog hr h1 x (b.angle i))
  rw [← Finset.sum_div, Finset.sum_neg_distrib, ← he] at hs
  have hm : -(↑(2:ℕ) * Real.log ‖(partitionPoly b.activity).eval (ray r x)‖)/2 =
      -Real.log ‖(partitionPoly b.activity).eval (ray r x)‖ := by push_cast; ring
  rw [hm] at hs
  refine (hs.div_const (b.size:ℝ)).congr_fun ?_
  intro j
  unfold coeff Box.G moment Box.w
  simp only [Finset.sum_div, Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  ring


/-- The real-axis sum recovers the negative of the normalized pressure. -/
theorem box_sum (b : Box) {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) :
    HasSum (coeff b.G r) (-b.p r) := by
  have h := (logModulus b hr h1 0).2
  simpa [ray, partitionPoly_real, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (b.partition_pos hr), Box.p, neg_div] using h

/-- The absolute sum is finite in the open disk. -/
theorem box_abs (b : Box) {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) :
    Summable fun j : ℕ => |coeff b.G r j| :=
  (box_sum b hr h1).summable.abs

/-- Nonnegative coefficients maximize the partition modulus on the positive ray. -/
theorem box_min (b : Box) {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) (n : ℕ) (x : ℝ) :
    (∑' j, coeff b.G r j) ≤ ∑' j : ℕ, coeff b.G r j * Real.cos ((j:ℝ)*x/n) := by
  obtain ⟨hpos,hs⟩ := logModulus b hr h1 (x/n)
  have hle : ‖(partitionPoly b.activity).eval (ray r (x/n))‖ ≤ partition b.activity r := by
    rw [partitionPoly_eval, partition]
    refine (norm_sum_le _ _).trans (sum_le_sum fun S _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (b.positive S),
      norm_pow, ray_norm hr]
  simp_rw [← mul_div_assoc] at hs
  rw [(box_sum b hr h1).tsum_eq, hs.tsum_eq, Box.p, ← neg_div]
  exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hpos hle)) (by positivity)

/-- Summability of the curvature term also follows from the spectral data. -/
theorem box_curvature_summable (b : Box) {s : ℝ} (hs : 0 ≤ s) (h1 : s < 1) :
    Summable fun j : ℕ => (j:ℝ)^2 * b.G j * s^j := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 2
    (show ‖s‖ < 1 by simpa only [Real.norm_eq_abs, abs_of_nonneg hs])
  refine h.of_norm_bounded fun j => ?_
  have hG : |b.G j| ≤ 1 := by
    unfold Box.G moment
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans _ (b.w_sum.le)
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul, abs_of_nonneg (b.w_nonneg i)]
    exact mul_le_of_le_one_right (b.w_nonneg i) (Real.abs_cos_le_one _)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)^2),
    abs_of_nonneg (pow_nonneg hs j)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hG) (pow_nonneg hs j)

end IsingBounds.Sharp
