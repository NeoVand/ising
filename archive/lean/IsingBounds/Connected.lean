import IsingBounds.ConnectedBase
import IsingBounds.PowerX
import IsingBounds.PowerTail

/-!
# Connected susceptibility without the spontaneous magnetization as input

Under the explicit sign condition Dⱼ − m j ≥ 0, the normalized residual
squares satisfy the hypotheses of the Laplace Tauberian theorem. The input
to the final difference 2 Xₙ − X₂ₙ only consists of the original moments.
-/
noncomputable section
open Filter Topology
namespace IsingBounds.Stable
open Connected HighTemp

variable {b : ℕ → Box} {G : ℕ → ℝ} (s : Stable b G) {m χ : ℝ}
    (hm : m < 1) (hχ : 0 < χ) (hD : ∀ j : ℕ, 0 ≤ D G j - m*j)
    (hc : Tendsto (fun h => (fieldMag G h - m)/h) (𝓝[>] 0) (𝓝 χ))
include s hm hχ hD hc

theorem connected_cumulative :
    Tendsto (fun n => S (residual G m) n / (n:ℝ)^(1:ℝ)) atTop (𝓝 (χ/(1-m)/2)) := by
  have hp := sub_pos.mpr hm
  have hh : Tendsto (fun h => fieldMag (residual G m) h / h^(1:ℝ))
      (𝓝[>] 0) (𝓝 (χ/(1-m))) := by
    apply (hc.div_const (1-m)).congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [residual_field s hm hh, Real.rpow_one, div_right_comm]
  have hl := Karamata.laplace_limit hh
  rw [show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one] at hl
  have hnn (j : ℕ) : 0 ≤ D (residual G m) (j+1) := by
    rw [residual_D G hm]
    exact div_nonneg (hD _) hp.le
  have hs (x : ℝ) (hx : 0 < x) :
      Summable (fun j => D (residual G m) (j+1) * Real.exp (-x)^j) :=
    (residual_sum s hm (t := Real.exp (-x))
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)⟩).summable
  have ht := Karamata.power_series (ρ := 1) zero_lt_one (by positivity) hnn hs hl
  rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, one_mul, div_one] at ht
  exact ht

theorem connected_residual_limit :
    Tendsto (fun n => X (residual G m) n) atTop (𝓝 (χ/(1-m))) := by
  have ht := X_power le_rfl (s.connected_cumulative hm hχ hD hc)
  rw [show 4*(χ/(1-m)/2)/(1+1) = χ/(1-m) by ring] at ht
  simpa only [sub_self, Real.rpow_zero, div_one] using ht

/-- A two-scale estimator of the connected susceptibility. Neither the
spontaneous magnetization nor its finite-order estimate occurs in the sum. -/
theorem connected_response :
    Tendsto (fun n : ℕ => 2*X G n - X G (2*n)) atTop (𝓝 χ) := by
  have hd : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop N] with n hn
    omega
  have hx := s.connected_residual_limit hm hχ hD hc
  have h := (((hx.const_mul 2).sub (hx.comp hd)).const_mul (1-m)).sub
    (tendsto_natCast_atTop_atTop.const_div_atTop m)
  have hp := sub_pos.mpr hm
  rw [show (1-m)*(2*(χ/(1-m)) - χ/(1-m)) - 0 = χ by field_simp; ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (cancel_X G hm hn).symm

/-- The zero-field tail after subtraction of m times the exact linear weight. -/
theorem connected_tail {p : ℝ} (hp : Tendsto (fun k => seriesPartial G k 1) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 *
      (fillTail G 0 (n-1) 1 - p - m*seriesTail (n-1) 1)) atTop (𝓝 (χ/4)) := by
  have hpr : Tendsto (fun k => seriesPartial (residual G m) k 1) atTop (𝓝 (p/(1-m))) := by
    apply (hp.div_const (1-m)).congr'
    exact Eventually.of_forall fun k => (residual_series G hm k).symm
  have ht := (tail_power (by norm_num : (1:ℝ) < 3)
    (s.connected_cumulative hm hχ hD hc) hpr).const_mul (1-m)
  have hpos := sub_pos.mpr hm
  rw [show (3:ℝ)-1 = 2 by norm_num,
    show (1-m)*(χ/(1-m)/2*1/2) = χ/4 by field_simp; ring] at ht
  apply ht.congr'
  filter_upwards with n
  rw [Real.rpow_two, fillTail, fillTail, residual_series G hm]
  field_simp
  ring

end IsingBounds.Stable

namespace IsingBounds
open Connected

/-- Estimate the intercept and slope of the small-field magnetization from
the two triangular sums at orders n and 2n. -/
def interceptEstimate (G : ℕ → ℝ) (n : ℕ) := 3*(X G (2*n)-X G n)/(2*(n:ℝ))

/-- A pressure approximation using only the original moment sequence. -/
def connectedEstimate (G : ℕ → ℝ) (n : ℕ) :=
  fillTail G (interceptEstimate G n) (n-1) 1 - (2*X G n-X G (2*n))/(4*(n:ℝ)^2)

namespace Stable
variable {b : ℕ → Box} {G : ℕ → ℝ} (s : Stable b G) {m χ : ℝ}
    (hm : m < 1) (hχ : 0 < χ) (hD : ∀ j : ℕ, 0 ≤ D G j - m*j)
    (hc : Tendsto (fun h => (fieldMag G h - m)/h) (𝓝[>] 0) (𝓝 χ))
include s hm hχ hD hc

theorem connected_intercept :
    Tendsto (fun n : ℕ => (n:ℝ)*(interceptEstimate G n-m)) atTop (𝓝 0) := by
  have hd : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop N] with n hn
    omega
  have hx := s.connected_residual_limit hm hχ hD hc
  have h := (((hx.comp hd).sub hx).const_mul (3*(1-m)/2)).add
    (tendsto_natCast_atTop_atTop.const_div_atTop (m/2))
  rw [sub_self, mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Function.comp_apply, interceptEstimate, residual_X G hm hn,
    residual_X G hm (show 0 < 2*n by omega)]
  push_cast
  field_simp
  ring

/-- Both terms of the pressure error can be removed without supplying m or χ. -/
theorem connected_acceleration {p : ℝ}
    (hp : Tendsto (fun k => seriesPartial G k 1) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * (connectedEstimate G n - p)) atTop (𝓝 0) := by
  have hw : Tendsto (fun n : ℕ => (n:ℝ)*seriesTail (n-1) 1) atTop (𝓝 1) := by
    have h := ((tendsto_atTop_add_const_right _ 1
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop (1/2)).const_sub 1
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have e := scaled_tail_at_one (n-1)
    rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel, show (n:ℝ)-1+2 = n+1 by ring] at e
    rw [e]
    field_simp
  have h := ((s.connected_tail hm hχ hD hc hp).sub
    ((s.connected_intercept hm hχ hD hc).mul hw)).sub
      ((s.connected_response hm hχ hD hc).div_const 4)
  rw [zero_mul, sub_zero, sub_self] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [connectedEstimate, fillTail, fillTail]
  field_simp
  ring

end Stable
end IsingBounds
