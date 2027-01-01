import IsingBounds.Adaptive
import IsingBounds.HighTempTorus
import IsingBounds.Applications

/-! # The asymptotic relative error of the data-only correction -/
noncomputable section
open Filter Topology Set
namespace IsingBounds

variable {G : ℕ → ℝ} {ρ B p : ℝ} (hr : ρ ∈ Icc (1:ℝ) 2) (hb : 0 < B)
    (hs : Tendsto (fun n : ℕ => HighTemp.S G n / (n:ℝ)^ρ) atTop (𝓝 B))
    (hp : Tendsto (fun n => seriesPartial G n 1) atTop (𝓝 p))
include hr hb hs hp

theorem amplitude_ratio :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * (fillTail G 0 (n-1) 1 - p) / X G n)
      atTop (𝓝 (amplitude ρ)) := by
  have hp' : ρ < 3 := by linarith [hr.2]
  have hρ : 0 < ρ+1 := by linarith [hr.1]
  have h := (tail_power hp' hs hp).div (X_power hr.1 hs) (by positivity)
  rw [show B*ρ/(3-ρ) / (4*B/(ρ+1)) = amplitude ρ by unfold amplitude; field_simp] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by positivity
  rw [Pi.div_apply, div_div_eq_mul_div, mul_right_comm, ← Real.rpow_add hn',
    show 3-ρ+(ρ-1) = 2 by ring, Real.rpow_two]

/-- Absolute little-o improvement at precisely the order of the original loss. -/
theorem adaptive_limit :
    Tendsto (fun n : ℕ => (n:ℝ)^(3-ρ) * (adaptive G n - p)) atTop (𝓝 0) := by
  have h := (tail_power (by linarith [hr.2] : ρ < 3) hs hp).sub (predict_limit hr hb hs)
  rw [sub_self] at h
  apply h.congr'
  filter_upwards with n
  unfold adaptive
  ring

/-- Relative to the *actual* missing tail the corrected error tends to zero. -/
theorem adaptive_relative :
    Tendsto (fun n : ℕ => (adaptive G n - p) / (fillTail G 0 (n-1) 1 - p))
      atTop (𝓝 0) := by
  have hρ : 0 < ρ := by linarith [hr.1]
  have h3 : 0 < 3-ρ := by linarith [hr.2]
  have h := (adaptive_limit hr hb hs hp).div
    (tail_power (by linarith : ρ < 3) hs hp) (by positivity)
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact mul_div_mul_left _ _ (by positivity)

end IsingBounds
