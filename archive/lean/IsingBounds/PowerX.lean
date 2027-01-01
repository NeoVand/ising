import IsingBounds.PowerXStolz
import IsingBounds.PowerDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Response amplitude and an estimator of the cumulative exponent

An asymptotic power law for the cumulative sum of squares suffices.
There is no pointwise asymptotic assumption on the individual squares.
-/
noncomputable section
open Filter Topology Finset
namespace IsingBounds

/-- Discrete integration of a power asymptotic. -/
theorem sum_power_limit {f : ℕ → ℝ} {ρ B : ℝ} (hr : 0 < ρ+1)
    (hf : Tendsto (fun n : ℕ => f n / (n:ℝ)^ρ) atTop (𝓝 B)) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, f i) / (n:ℝ)^(ρ+1)) atTop (𝓝 (B/(ρ+1))) := by
  have hd := power_diff (ρ+1)
  rw [add_sub_cancel_right] at hd
  refine stolz_atTop (A := fun n => ∑ i ∈ range n, f i) (d := fun n : ℕ => (n:ℝ)^(ρ+1))
    ((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop) ?_ ?_
  · filter_upwards with n
    exact sub_pos.mpr (Real.rpow_lt_rpow (Nat.cast_nonneg _) (by exact_mod_cast n.lt_succ_self) hr)
  · apply (hf.div hd hr.ne').congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Pi.div_apply, sum_range_succ, add_sub_cancel_left, Nat.cast_succ]
    field_simp

variable {G : ℕ → ℝ} {ρ B : ℝ}

/-- The exact response amplitude corresponding to Sₙ ∼ B n^ρ. -/
theorem X_power (hρ : 1 ≤ ρ)
    (hS : Tendsto (fun n : ℕ => HighTemp.S G n / (n:ℝ)^ρ) atTop (𝓝 B)) :
    Tendsto (fun n : ℕ => X G n / (n:ℝ)^(ρ-1)) atTop (𝓝 (4*B/(ρ+1))) := by
  have ht := (sum_power_limit (by linarith : 0 < ρ+1) hS).const_mul 4
  rw [← mul_div_assoc] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (0:ℝ) < n := by positivity
  rw [← mul_div_assoc, ← X_cumulative, Real.rpow_add_one hp.ne', Real.rpow_sub hp, Real.rpow_one]
  field_simp

/-- The amplitude cancels from the ratio, recovering ρ+1. -/
theorem X_ratio (hρ : 1 ≤ ρ) (hb : 0 < B)
    (hS : Tendsto (fun n : ℕ => HighTemp.S G n / (n:ℝ)^ρ) atTop (𝓝 B)) :
    Tendsto (fun n : ℕ => 4 * HighTemp.S G n / ((n:ℝ) * X G n)) atTop (𝓝 (ρ+1)) := by
  have hr : 0 < ρ+1 := by linarith
  have ht := (hS.const_mul 4).div (X_power hρ hS) (by positivity)
  rw [show 4*B/(4*B/(ρ+1)) = ρ+1 by field_simp] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (0:ℝ) < n := by positivity
  rw [Pi.div_apply, Real.rpow_sub hp, Real.rpow_one]
  field_simp

end IsingBounds
