import IsingBounds.Kernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrating the finite Fourier bound

The pressure here is normalized by the all-aligned weight. Cancelling the
factor of fugacity in the filter gives an integrand continuous at zero.
Only continuity of the pressure is required at either endpoint.
-/

noncomputable section
open Set MeasureTheory

namespace IsingBounds

def density (G : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (t^(n-1) + t^(2*n-1) - ∑ j ∈ Finset.range (n-1),
    G (j+1) * (t^j-t^(2*n-(j+1)-1))) / (1+t^n)^2

def upper (G : ℕ → ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..r, density G n t

def width (n : ℕ) (r : ℝ) : ℝ :=
  2*r^n / (n*(1+r^n))

/-- The apparent singularity at the origin has been cancelled in `density`. -/
theorem density_eq (G : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    density G n t = (1 - filt G n t) / (2*t) := by
  have hsum :
      (∑ j ∈ Finset.range (n-1), G (j+1) * (t^j-t^(2*n-(j+1)-1))) * t =
       ∑ j ∈ Finset.range (n-1), G (j+1) * (t^(j+1)-t^(2*n-(j+1))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have hne : 2*n-(j+1) ≠ 0 := by omega
    rw [mul_assoc, sub_mul, pow_sub_one_mul hne, pow_succ t j]
  have h2 : 2*n ≠ 0 := by omega
  have hpos : 0 < 1 + t^n := by positivity
  unfold density filt
  rw [eq_div_iff (by positivity : 2*t ≠ 0), div_mul_eq_mul_div, mul_comm 2 t,
    ← mul_assoc, sub_mul, add_mul, hsum, pow_sub_one_mul hn.ne', pow_sub_one_mul h2]
  rw [show t^(2*n) = (t^n)^2 by rw [mul_comm 2 n, pow_mul]]
  field_simp
  ring

theorem density_continuousOn (G : ℕ → ℝ) (n : ℕ) :
    ContinuousOn (density G n) (Ici 0) := by
  unfold density
  fun_prop (disch := intro x hx; have hx' := mem_Ici.mp hx; positivity)

theorem upper_continuousOn (G : ℕ → ℝ) (n : ℕ) :
    ContinuousOn (upper G n) (Icc 0 1) := by
  have hc : ContinuousOn (density G n) (Icc 0 1) :=
    (density_continuousOn G n).mono (fun _ hx => hx.1)
  rw [← uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  apply intervalIntegral.continuousOn_primitive_interval
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact hc.integrableOn_Icc

theorem upper_hasDerivAt (G : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (upper G n) ((1 - filt G n t) / (2*t)) t := by
  have hc := density_continuousOn G n
  have hpos : ContinuousOn (density G n) (Ioi 0) := hc.mono Ioi_subset_Ici_self
  rw [← density_eq G n hn t ht]
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.le]
    exact hc.mono (fun _ hx => hx.1)
  · exact hpos.stronglyMeasurableAtFilter isOpen_Ioi t ht
  · exact hpos.continuousAt (Ioi_mem_nhds ht)

theorem width_continuousOn (n : ℕ) (hn : 0 < n) :
    ContinuousOn (width n) (Icc 0 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold width
  fun_prop (disch := intro x hx; have hx' := hx.1; positivity)

theorem width_hasDerivAt (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (width n) (4*t^n/(1+t^n)^2 / (2*t)) t := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow := hasDerivAt_pow n t
  have h := (hpow.const_mul (2:ℝ)).fun_div ((hpow.const_add 1).const_mul (n:ℝ))
    (by dsimp; positivity)
  unfold width
  convert h using 1
  rw [show t^(n-1) = t^n / t from (eq_div_iff ht.ne').2 (pow_sub_one_mul hn.ne' t)]
  field_simp
  ring

private lemma nonneg_from_deriv (f f' : ℝ → ℝ) (hc : ContinuousOn f (Icc 0 1))
    (hz : f 0 = 0) (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt f (f' t) t)
    (hpos : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ f' t) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    0 ≤ f r := by
  have hmon : MonotoneOn f (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc _ _) hc
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t ht).hasDerivWithinAt
    · rw [interior_Icc]
      exact hpos
  have h := hmon (show (0:ℝ) ∈ Icc 0 1 by simp) hr hr.1
  rwa [hz] at h

/-- Integrating the pointwise filter inequality gives a one-sided pressure
interval on the whole closed fugacity interval, including zero field. -/
theorem integrate_filter (p M : ℝ → ℝ) (G : ℕ → ℝ) (n : ℕ) (hn : 0 < n)
    (hp : ContinuousOn p (Icc 0 1)) (hp0 : p 0 = 0)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt p ((1-M t)/(2*t)) t)
    (hb : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ M t - filt G n t ∧
      M t - filt G n t ≤ 4*t^n/(1+t^n)^2)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    0 ≤ upper G n r - p r ∧ upper G n r - p r ≤ width n r := by
  let loss := fun t => (M t - filt G n t) / (2*t)
  have hc := (upper_continuousOn G n).sub hp
  have hz : (upper G n - p) 0 = 0 := by simp [upper, hp0]
  have hderiv : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (upper G n - p) (loss t) t := by
    intro t ht
    have h := (upper_hasDerivAt G n hn t ht.1).sub (hd t ht)
    rw [div_sub_div_same, show 1 - filt G n t - (1 - M t) = M t - filt G n t by ring] at h
    exact h
  constructor
  · refine nonneg_from_deriv _ loss hc hz hderiv ?_ r hr
    intro t ht
    exact div_nonneg (hb t ht).1 (mul_nonneg (by norm_num) ht.1.le)
  · apply sub_nonneg.mp
    refine nonneg_from_deriv (width n - (upper G n - p))
      (fun t => 4*t^n/(1+t^n)^2 / (2*t) - loss t)
      ((width_continuousOn n hn).sub hc) ?_ ?_ ?_ r hr
    · rw [Pi.sub_apply, hz]
      simp [width, zero_pow hn.ne']
    · intro t ht
      exact (width_hasDerivAt n hn t ht.1).sub (hderiv t ht)
    · intro t ht
      exact sub_nonneg.mpr (div_le_div_of_nonneg_right (hb t ht).2
        (mul_nonneg (by norm_num) ht.1.le))

end IsingBounds
