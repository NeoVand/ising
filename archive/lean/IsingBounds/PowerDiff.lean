import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

noncomputable section
open Filter Topology
namespace IsingBounds

theorem power_diff (r : ℝ) :
    Tendsto (fun n : ℕ => (((n:ℝ)+1)^r - (n:ℝ)^r) / (n:ℝ)^(r-1)) atTop (𝓝 r) := by
  have h := (Real.hasDerivAt_rpow_const (x:=(1:ℝ)) (p:=r)
    (.inl one_ne_zero)).tendsto_slope_zero_right
  simp only [Real.one_rpow, mul_one, smul_eq_mul] at h
  apply (h.comp (tendsto_inv_atTop_nhdsGT_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by positivity
  have he : 1 + (n:ℝ)⁻¹ = (n+1)/(n:ℝ) := by field_simp
  simp only [Function.comp_apply, inv_inv, he, Real.div_rpow (by positivity : (0:ℝ) ≤ n+1) hn'.le,
    Real.rpow_sub hn', Real.rpow_one]
  field_simp

end IsingBounds
