import IsingBounds.PhaseExponent
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Conversion between the physical field and the rational response variable -/
noncomputable section
open Filter Topology
namespace IsingBounds

private def correction (t : ℝ) := (-Real.log t / 2) / ((1-t)/(1+t))

private theorem correction_limit : Tendsto correction (𝓝[<] 1) (𝓝 1) := by
  have hs := (Real.hasDerivAt_log one_ne_zero).tendsto_slope.mono_left (nhdsLT_le_nhdsNE 1)
  have ht : Tendsto (fun t : ℝ => (1+t)/2) (𝓝[<] 1) (𝓝 1) := by
    have h : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add h).div_const 2
  rw [inv_one] at hs
  have hh := hs.mul ht
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht'
  have h₁ : 0 < 1-t := sub_pos.mpr ht'.2
  have h₂ : 0 < 1+t := add_pos zero_lt_one ht'.1
  rw [slope_def_field, Real.log_one, sub_zero, correction, show t-1 = -(1-t) by ring]
  field_simp

private theorem field_to_fugacity :
    Tendsto (fun h : ℝ => Real.exp (-2*h)) (𝓝[>] 0) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (h.const_mul (-2)).rexp
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact (field_fugacity hh).2

private theorem fugacity_to_field :
    Tendsto (fun t : ℝ => -Real.log t / 2) (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (((Real.continuousAt_log one_ne_zero).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Set.Iio 1))).neg.div_const 2)
  · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
    exact div_pos (neg_pos.mpr (Real.log_neg ht.1 ht.2)) (by norm_num)

private theorem correction_eq {G : ℕ → ℝ} {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    fieldMag G (-Real.log t / 2) / (-Real.log t / 2) * correction t =
      bulkMag G t / ((1-t)/(1+t)) := by
  rw [correction, div_mul_div_cancel₀ (ne_of_gt
      (div_pos (neg_pos.mpr (Real.log_neg ht.1 ht.2)) (by norm_num : (0:ℝ)<2))),
    fieldMag, show -2 * (-Real.log t / 2) = Real.log t by ring, Real.exp_log ht.1]

private theorem correction_inv_eq {G : ℕ → ℝ} {h : ℝ} (hh : 0 < h) :
    bulkMag G (Real.exp (-2*h)) / ((1-Real.exp (-2*h))/(1+Real.exp (-2*h))) *
      (correction (Real.exp (-2*h)))⁻¹ = fieldMag G h / h := by
  rw [← correction_eq (field_fugacity hh), Real.log_exp, show -(-2*h)/2 = h by ring,
    mul_inv_cancel_right₀]
  rw [correction, Real.log_exp, show -(-2*h)/2 = h by ring]
  exact ne_of_gt (div_pos hh (div_pos (sub_pos.mpr (field_fugacity hh).2)
    (add_pos zero_lt_one (Real.exp_pos _))))

theorem susceptibility_iff {G : ℕ → ℝ} {χ : ℝ} :
    Tendsto (fun h => fieldMag G h / h) (𝓝[>] 0) (𝓝 χ) ↔
    Tendsto (fun t => bulkMag G t / ((1-t)/(1+t))) (𝓝[<] 1) (𝓝 χ) := by
  constructor
  · intro h
    have ht := (h.comp fugacity_to_field).mul correction_limit
    rw [mul_one] at ht
    apply ht.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht'
    exact correction_eq ht'
  · intro h
    have ht := (h.comp field_to_fugacity).mul
      ((correction_limit.inv₀ one_ne_zero).comp field_to_fugacity)
    rw [inv_one, mul_one] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact correction_inv_eq hv

theorem susceptibility_infinite_iff {G : ℕ → ℝ} :
    Tendsto (fun h => fieldMag G h / h) (𝓝[>] 0) atTop ↔
    Tendsto (fun t => bulkMag G t / ((1-t)/(1+t))) (𝓝[<] 1) atTop := by
  constructor
  · intro h
    apply ((h.comp fugacity_to_field).atTop_mul_pos zero_lt_one correction_limit).congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
    exact correction_eq ht
  · intro h
    have hl := (correction_limit.inv₀ one_ne_zero).comp field_to_fugacity
    rw [inv_one] at hl
    apply ((h.comp field_to_fugacity).atTop_mul_pos zero_lt_one hl).congr'
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact correction_inv_eq hv

end IsingBounds
