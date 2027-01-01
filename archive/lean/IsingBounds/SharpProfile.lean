import IsingBounds.SharpWeights
import IsingBounds.SharpMoment
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The compact frequency profile of the pressure filter

The profile is normalized at the origin by continuity. Its reflection
identity is a total derivative. An integrable bound on the deficit
gives a one-sided slope bound at the origin.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
namespace IsingBounds.Sharp

def profileFn (s u : ℝ) : ℝ :=
  s * (exp (-s*u) - exp (-(2-s)*u)) / (1+exp (-u))^2

/-- Nonnegative frequency profile on the positive half-axis. -/
def profile (s : ℝ) : ℝ :=
  if s = 0 then 1 else if s < 1 then ∫ u in Ioi (0:ℝ), profileFn s u else 0

@[simp] theorem profile_zero : profile 0 = 1 := by simp [profile]

theorem profile_out {s : ℝ} (h : 1 ≤ s) : profile s = 0 := by
  simp [profile, show s ≠ 0 by linarith, not_lt.mpr h]

theorem profile_eq {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    profile s = ∫ u in Ioi (0:ℝ), profileFn s u := by
  simp [profile, hs.1.ne', hs.2]

theorem profileFn_nonneg {s u : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hu : 0 < u) :
    0 ≤ profileFn s u := by
  unfold profileFn
  apply div_nonneg (mul_nonneg hs.1.le (sub_nonneg.mpr ?_)) (by positivity)
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [hs.2]) hu.le)

theorem profile_nonneg (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ profile s := by
  rw [profile_eq hs]
  exact setIntegral_nonneg measurableSet_Ioi fun _ hu => profileFn_nonneg hs hu

theorem profileFn_integrable {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (profileFn s) (Ioi 0) := by
  have hc : Continuous (profileFn s) := by
    unfold profileFn
    fun_prop (disch := intros; positivity)
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs.1) 0).const_mul s).mono'
    hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_of_nonneg (profileFn_nonneg hs hu)]
  have hp := hs.1
  unfold profileFn
  refine (div_le_self (mul_nonneg hp.le (sub_nonneg.mpr (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith [hs.2]) (le_of_lt hu))))) ?_).trans ?_
  · nlinarith [exp_pos (-u), sq_nonneg (exp (-u))]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (exp_pos _).le) hp.le

private theorem exp_decay {s : ℝ} (hs : 0 < s) :
    Tendsto (fun u : ℝ => exp (-s*u)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hs)).mpr tendsto_id)

private theorem pair_deriv (s u : ℝ) :
    HasDerivAt (fun t => -(exp (-s*t)+exp (-(1-s)*t)) / (1+exp (-t)))
      (profileFn s u + profileFn (1-s) u) u := by
  have hd := ((((hasDerivAt_id' u).const_mul (-s)).exp.add
    ((hasDerivAt_id' u).const_mul (-(1-s))).exp).neg).div
      ((hasDerivAt_id' u).neg.exp.const_add 1) (by positivity)
  convert hd using 1
  have e1 : exp (-(2-s)*u) = exp (-(1-s)*u) * exp (-u) := by
    rw [← exp_add]; congr 1; ring
  have e2 : exp (-(2-(1-s))*u) = exp (-s*u) * exp (-u) := by
    rw [← exp_add]; congr 1; ring
  unfold profileFn
  rw [e1, e2]
  simp only [Pi.neg_apply, Pi.add_apply]
  field_simp
  ring

theorem profile_symm (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
    profile s + profile (1-s) = 1 := by
  have ht : 1-s ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hs.2, sub_lt_self 1 hs.1⟩
  have hlim : Tendsto (fun t => -(exp (-s*t)+exp (-(1-s)*t)) / (1+exp (-t)))
      atTop (𝓝 0) := by
    have hp := (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_add (1:ℝ)
    simpa only [Function.comp_def, add_zero, neg_zero, zero_div] using!
      ((exp_decay hs.1).add (exp_decay ht.1)).neg.div hp (by norm_num)
  rw [profile_eq hs, profile_eq ht, ← integral_add (profileFn_integrable hs)
    (profileFn_integrable ht)]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => pair_deriv s x)
    ((profileFn_integrable hs).add (profileFn_integrable ht)) hlim]
  norm_num

private def logistic (u : ℝ) : ℝ := exp (-u) / (1+exp (-u))

private theorem logistic_deriv (u : ℝ) :
    HasDerivAt (fun t => -log (1+exp (-t))) (logistic u) u := by
  convert (((hasDerivAt_id' u).neg.exp.const_add 1).log (by positivity)).neg using 1
  unfold logistic
  simp only [Pi.neg_apply]
  ring

private theorem logistic_lim : Tendsto (fun t => -log (1+exp (-t))) atTop (𝓝 0) := by
  have hp := (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_add (1:ℝ)
  simpa only [Function.comp_def, add_zero, log_one, neg_zero] using (hp.log (by norm_num)).neg

private theorem logistic_int : IntegrableOn logistic (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun u _ => logistic_deriv u)
    (fun _ _ => by unfold logistic; positivity) logistic_lim

private theorem logistic_mass : (∫ u in Ioi (0:ℝ), logistic u) = log 2 := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => logistic_deriv u) logistic_int logistic_lim]
  norm_num

private theorem deficit_le {s u : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hu : 0 < u) :
    s*exp (-s*u) - profileFn s u ≤ 2*s*logistic u := by
  have he : exp (-(2-s)*u) = exp (-(1-s)*u)*exp (-u) := by
    rw [← exp_add]; congr 1; ring
  have h1 : exp (-s*u) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [hs.1])
  have h2 : exp (-(1-s)*u) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [hs.2])
  have h3 : exp (-s*u)*exp (-(1-s)*u) = exp (-u) := by
    rw [← exp_add]; congr 1; ring
  have h4 : exp (-s*u) + exp (-(1-s)*u) ≤ 1 + exp (-u) := by
    linarith only [h3, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have h5 : 0 ≤ 2 + 2*exp (-u) - ((2+exp (-u))*exp (-s*u)+exp (-(1-s)*u)) := by
    linarith only [h4, mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 1+exp (-u) by positivity)]
  have hp := hs.1
  unfold profileFn logistic
  rw [he]
  field_simp
  rw [← neg_mul s u, mul_comm u (1-s), ← neg_mul (1-s) u]
  linear_combination mul_nonneg (exp_pos (-u)).le h5

theorem profile_linear (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
    1 - profile s ≤ 7/5*s := by
  have h := setIntegral_mono_on
    (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs.1) 0).const_mul s).sub (profileFn_integrable hs))
    (logistic_int.const_mul (2*s)) measurableSet_Ioi (fun _ hu => deficit_le hs hu)
  simp only [Pi.sub_apply] at h
  rw [integral_sub ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs.1) 0).const_mul s)
    (profileFn_integrable hs), integral_const_mul, integral_const_mul, logistic_mass,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hs.1), ← profile_eq hs] at h
  have he : s * (-exp (-s*0) / -s) = 1 := by
    rw [mul_zero, exp_zero]
    have hp := hs.1
    field_simp
  rw [he] at h
  linarith only [h, mul_le_mul_of_nonneg_left
    (show log 2 ≤ 7/10 by linarith [log_two_lt_d9]) hs.1.le]

theorem profile_integrable : IntervalIntegrable profile volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hc : Continuous (Function.uncurry profileFn) := by
    unfold Function.uncurry profileFn
    fun_prop (disch := intros; positivity)
  have hm : Measurable (fun s => ∫ u in Ioi (0:ℝ), profileFn s u) :=
    hc.stronglyMeasurable.integral_prod_right.measurable
  have hM : Measurable profile := by
    unfold profile
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (Measurable.ite measurableSet_Iio hm measurable_const)
  refine (integrableOn_const (s := Ioo (0:ℝ) 1) (C := (1:ℝ)) (by simp)).mono'
    hM.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_of_nonneg (profile_nonneg s hs)]
  linarith only [profile_symm s hs, profile_nonneg (1-s) ⟨sub_pos.mpr hs.2, sub_lt_self 1 hs.1⟩]


theorem profile_cosine (x : ℝ) :
    1/2-x^2/20 ≤ ∫ s in (0:ℝ)..1, profile s * cos (s*x) :=
  cosine_bound profile_integrable profile_nonneg profile_symm profile_linear x

private theorem subst_exp_neg (f : ℝ → ℝ) :
    (∫ t in (0:ℝ)..1, f t) = ∫ u in Ioi (0:ℝ), exp (-u) * f (exp (-u)) := by
  have he : (∫ t in Ioo (0:ℝ) 1, f t) = ∫ x in Iio (0:ℝ), exp x * f (exp x) := by
    simpa only [image_exp_Iio, exp_zero, abs_of_pos (exp_pos _), smul_eq_mul] using
      integral_image_eq_integral_abs_deriv_smul
        (measurableSet_Iio (a := (0:ℝ))) (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt)
        (fun x _ y _ hxy => exp_injective hxy) f
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, he]
  simpa only [neg_zero, integral_Iic_eq_integral_Iio] using
    (integral_comp_neg_Ioi 0 (fun x : ℝ => exp x * f (exp x))).symm

private theorem sample {j n : ℕ} (hj : 0 < j) (hn : j < n) (u : ℝ) :
    (n:ℝ) * profileFn (j/n) (n*u) =
      (j:ℝ) * (exp (-u) * weightFn n j (exp (-u))) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hj.trans hn
  have e1 : exp (-((j:ℝ)/n)*(n*u)) = exp (-u)^j := by
    rw [← exp_nat_mul]
    congr 1
    field_simp
  have e2 : exp (-(2-(j:ℝ)/n)*(n*u)) = exp (-u)^(2*n-j) := by
    rw [← exp_nat_mul, Nat.cast_sub (by omega)]
    push_cast
    congr 1
    field_simp
  have e3 : exp (-((n:ℝ)*u)) = exp (-u)^n := by rw [← exp_nat_mul, mul_neg]
  have e4 (k : ℕ) (hk : 1 ≤ k) : exp (-u) * exp (-u)^(k-1) = exp (-u)^k := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  unfold profileFn weightFn
  rw [e1, e2, e3, ← mul_div_assoc (exp (-u)), mul_sub (exp (-u)), e4 _ hj, e4 _ (by omega)]
  field_simp

/-- Sampling the continuous profile recovers exactly the integrated
finite Fourier weights. The value at j=0 does not enter the sum. -/
theorem profile_weight {n j : ℕ} (hn : 0 < n) (hj : 0 < j) :
    profile ((j:ℝ)/n) = weight n j := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [weight]
  split_ifs with h
  · have hs : (j:ℝ)/n ∈ Ioo (0:ℝ) 1 := by
      exact ⟨by positivity, (div_lt_one hp).mpr (by exact_mod_cast h)⟩
    have he := integral_comp_mul_left_Ioi' (profileFn ((j:ℝ)/n)) 0 hp
    rw [mul_zero, smul_eq_mul] at he
    rw [profile_eq hs, ← he, subst_exp_neg, ← integral_const_mul, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ => sample hj h u
  · exact profile_out ((one_le_div hp).mpr (by exact_mod_cast le_of_not_gt h))

end IsingBounds.Sharp
