import IsingBounds.KaramataTest

/-! # A continuous sandwich for the cumulative coefficients

The test ramp u v equals the reciprocal exponential for logarithmic
coordinate at most u, and vanishes at or past v. Thus it cancels the
exponential tilt on the desired interval.
-/
noncomputable section
open Filter Topology MeasureTheory Real Finset
namespace IsingBounds.Karamata
open Taub

def ramp (u v y : ℝ) :=
  min 1 (max 0 ((y - exp (-v)) / (exp (-u) - exp (-v)))) / max (exp (-v)) y

theorem ramp_cont (u v : ℝ) : Continuous (ramp u v) := by
  unfold ramp
  apply Continuous.div
  · fun_prop
  · fun_prop
  intro y
  exact (lt_of_lt_of_le (exp_pos _) (le_max_left _ y)).ne'

theorem ramp_nonneg (u v y : ℝ) : 0 ≤ ramp u v y := by
  unfold ramp
  exact div_nonneg (le_min zero_le_one (le_max_left _ _)) (le_max_of_le_left (exp_pos _).le)

theorem ramp_before {u v y : ℝ} (huv : u < v) (hy : exp (-u) ≤ y) : ramp u v y = 1/y := by
  have ht : exp (-v) < exp (-u) := exp_lt_exp.mpr (neg_lt_neg huv)
  have h : 1 ≤ (y-exp (-v))/(exp (-u)-exp (-v)) :=
    (one_le_div (sub_pos.mpr ht)).mpr (sub_le_sub_right hy _)
  rw [ramp, min_eq_left (h.trans (le_max_right _ _)), max_eq_right (ht.le.trans hy)]

theorem ramp_after {u v y : ℝ} (huv : u < v) (hy : y ≤ exp (-v)) : ramp u v y = 0 := by
  have ht : exp (-v) < exp (-u) := exp_lt_exp.mpr (neg_lt_neg huv)
  have h : (y-exp (-v))/(exp (-u)-exp (-v)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) (sub_nonneg.mpr ht.le)
  rw [ramp, max_eq_left h, min_eq_right zero_le_one, zero_div]

theorem ramp_le (u v : ℝ) {y : ℝ} (hy : 0 < y) : ramp u v y ≤ 1/y := by
  exact div_le_div₀ zero_le_one (min_le_left _ _) hy (le_max_right _ _)

private def cut (ρ c : ℝ) : ℝ → ℝ :=
  (Set.Ioc 0 c).indicator (fun x => x^(ρ-1))

private theorem cut_integral {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) :
    (∫ x in Set.Ioi (0:ℝ), cut ρ c x) = c^ρ/ρ := by
  rw [cut, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self, ← intervalIntegral.integral_of_le hc.le,
    integral_rpow (Or.inl (show -1 < ρ-1 by linarith)), sub_add_cancel,
    Real.zero_rpow hρ.ne', sub_zero]

private theorem cut_integrable {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) :
    IntegrableOn (cut ρ c) (Set.Ioi 0) := by
  by_contra h
  have hh := cut_integral hρ hc
  rw [integral_undef h] at hh
  exact (show 0 < c ^ ρ / ρ by positivity).ne hh

theorem ref_bounds {ρ u v : ℝ} (hρ : 0 < ρ) (hu : 0 < u) (huv : u < v) :
    u^ρ/ρ ≤ ref ρ (ramp u v) ∧ ref ρ (ramp u v) ≤ v^ρ/ρ := by
  have hr := ref_integrable hρ (ramp_cont u v)
  constructor
  · rw [← cut_integral hρ hu]
    apply setIntegral_mono_on (cut_integrable hρ hu) hr measurableSet_Ioi
    intro x hx
    by_cases hxu : x ≤ u
    · rw [cut, Set.indicator_of_mem (show x ∈ Set.Ioc 0 u from ⟨hx,hxu⟩),
        ramp_before huv (exp_le_exp.mpr (neg_le_neg hxu)),density]
      field_simp; exact le_rfl
    · rw [cut, Set.indicator_of_notMem (show x ∉ Set.Ioc 0 u from fun h => hxu h.2)]
      exact mul_nonneg (density_pos ρ hx).le (ramp_nonneg _ _ _)
  · rw [← cut_integral hρ (hu.trans huv)]
    apply setIntegral_mono_on hr (cut_integrable hρ (hu.trans huv)) measurableSet_Ioi
    intro x hx
    by_cases hxv : x ≤ v
    · rw [cut, Set.indicator_of_mem (show x ∈ Set.Ioc 0 v from ⟨hx,hxv⟩)]
      refine (mul_le_mul_of_nonneg_left (ramp_le u v (exp_pos (-x))) (density_pos ρ hx).le).trans ?_
      unfold density
      exact le_of_eq (by field_simp)
    · rw [cut, Set.indicator_of_notMem (show x ∉ Set.Ioc 0 v from fun h => hxv h.2),
        ramp_after huv (exp_le_exp.mpr (neg_le_neg (le_of_not_ge hxv))),mul_zero]

def partialRow (w : ℕ → ℕ → ℝ) (n : ℕ) := ∑ j ∈ range n, w n j / z n ^ j

namespace Moments
variable {w : ℕ → ℕ → ℝ} {ρ : ℝ} (m : Moments w ρ)
include m

theorem row_lower {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : u < 1) :
    row w n (ramp u 1) ≤ partialRow w n := by
  have hn' : 0 < (n:ℝ) := by positivity
  rw [row, tsum_eq_sum (s := range n)]
  · apply Finset.sum_le_sum
    intro j _
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (ramp_le _ _ (pow_pos (z_pos n) _)) (m.nn n j)
  · intro j hj
    have hh : (n:ℝ) ≤ j := by exact_mod_cast (le_of_not_gt (mt mem_range.mpr hj))
    have he : z n ^ j ≤ exp (-1) := by
      rw [z_pow,exp_le_exp, div_le_iff₀ hn']
      linarith
    rw [ramp_after hu he,mul_zero]

theorem row_upper {n : ℕ} (hn : 0 < n) {v : ℝ} (hv : 1 < v) :
    partialRow w n ≤ row w n (ramp 1 v) := by
  have hn' : 0 < (n:ℝ) := by positivity
  refine le_trans ?_ ((m.row_summable hn (ramp_cont 1 v)).sum_le_tsum (range n)
    (fun j _ => mul_nonneg (m.nn n j) (ramp_nonneg _ _ _)))
  apply Finset.sum_le_sum
  intro j hj
  have hh : (j:ℝ) < n := by exact_mod_cast mem_range.mp hj
  have he : exp (-1) ≤ z n ^ j := by
    rw [z_pow,exp_le_exp, le_div_iff₀ hn']
    linarith
  rw [ramp_before hv he,div_eq_mul_one_div]

theorem cumulative : Tendsto (partialRow w) atTop (𝓝 (1/ρ)) := by
  have hρ := m.pos
  have hc : ContinuousAt (fun c : ℝ => c^ρ/ρ) 1 :=
    (continuousAt_id.rpow_const (Or.inl one_ne_zero)).div_const _
  have hl : Tendsto (fun c : ℝ => c^ρ/ρ) (𝓝[<] 1) (𝓝 (1/ρ)) := by
    simpa only [one_rpow] using hc.continuousWithinAt (s := Set.Iio 1) |>.tendsto
  have hr : Tendsto (fun c : ℝ => c^ρ/ρ) (𝓝[>] 1) (𝓝 (1/ρ)) := by
    simpa only [one_rpow] using hc.continuousWithinAt (s := Set.Ioi 1) |>.tendsto
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨u,hu,hu'⟩ := ((hl.eventually (lt_mem_nhds ha)).and
      (Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num) : ∀ᶠ u in 𝓝[<] (1:ℝ), u ∈ Set.Ioo 0 1)).exists
    have hb := lt_of_lt_of_le (show a < u^ρ/ρ from hu) (ref_bounds hρ hu'.1 hu'.2).1
    filter_upwards [(m.tests (ramp_cont u 1)).eventually (lt_mem_nhds hb),
      eventually_gt_atTop 0] with n hn hn'
    exact lt_of_lt_of_le hn (m.row_lower hn' hu'.2)
  · intro a ha
    obtain ⟨v,hv,hv'⟩ := ((hr.eventually (gt_mem_nhds ha)).and
      (self_mem_nhdsWithin : ∀ᶠ v in 𝓝[>] (1:ℝ), v ∈ Set.Ioi 1)).exists
    have hb := lt_of_le_of_lt (ref_bounds hρ zero_lt_one hv').2 (show v^ρ/ρ < a from hv)
    filter_upwards [(m.tests (ramp_cont 1 v)).eventually (gt_mem_nhds hb),
      eventually_gt_atTop 0] with n hn hn'
    exact lt_of_le_of_lt (m.row_upper hn' hv') hn

end Moments
end IsingBounds.Karamata
