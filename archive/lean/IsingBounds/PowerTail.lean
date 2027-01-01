import IsingBounds.PowerTailBase
import IsingBounds.PowerDiff

/-!
# Exact pressure-tail amplitude from a power law for cumulative Fejér squares

The limit of the adjusted tail is 3B/(3−ρ). The boundary term contributes
B, so the pressure error has amplitude Bρ/(3−ρ). Only ρ < 3 is needed.
-/
noncomputable section
open Filter Topology
namespace IsingBounds
open HighTemp
namespace PowerTail

theorem decays {ρ : ℝ} (hρ : ρ < 3) :
    Tendsto (fun n : ℕ => (n:ℝ)^(ρ-3)) atTop (𝓝 0) := by
  simpa only [neg_sub, Function.comp_def] using
    (tendsto_rpow_neg_atTop (sub_pos.mpr hρ)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem power_step (ρ : ℝ) :
    Tendsto (fun n : ℕ => ((n:ℝ)^(ρ-3) - ((n+1:ℕ):ℝ)^(ρ-3)) / (n:ℝ)^(ρ-4))
      atTop (𝓝 (3-ρ)) := by
  have h := (power_diff (ρ-3)).neg
  rw [neg_sub] at h
  apply h.congr'
  filter_upwards with n
  rw [Nat.cast_succ, ← neg_div, neg_sub, show ρ-3-1 = ρ-4 by ring]

variable {G : ℕ → ℝ} {ρ B : ℝ}
    (hS : Tendsto (fun n => S G n / (n:ℝ)^ρ) atTop (𝓝 B))
include hS

theorem boundary :
    Tendsto (fun n => S G n * seriesWeight (n-1) 1 / (n:ℝ)^(ρ-3)) atTop (𝓝 B) := by
  have h := hS.div ((shift 1).mul (shift 2)) (by norm_num)
  rw [mul_one, div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by positivity
  simp only [Pi.div_apply, weight hn, Real.rpow_sub hn',
    Real.rpow_ofNat]
  field_simp

theorem R_step_limit (p : ℝ) :
    Tendsto (fun n => (R G p n - R G p (n+1)) / (n:ℝ)^(ρ-4)) atTop (𝓝 (3*B)) := by
  have h := ((shifted_S hS).const_mul 3).div
    (((shift 1).mul (shift 2)).mul (shift 3)) (by norm_num)
  rw [mul_one, mul_one, div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by positivity
  simp only [Pi.div_apply, step G p hn, Real.rpow_sub hn',
    Real.rpow_ofNat]
  field_simp

variable (hρ : ρ < 3) {p : ℝ}
    (hp : Tendsto (fun k => seriesPartial G k 1) atTop (𝓝 p))
include hρ hp

theorem R_zero : Tendsto (R G p) atTop (𝓝 0) := by
  have ht := seriesTail_tendsto (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
  have hf : Tendsto (fun n : ℕ => fillTail G 0 (n-1) 1) atTop (𝓝 p) := by
    simpa only [fillTail, sub_zero, one_mul, add_zero, Function.comp_def] using
      (hp.add ht).comp (tendsto_sub_atTop_nat 1)
  have h := (hf.sub_const p).add ((boundary hS).mul (decays hρ))
  rw [sub_self, mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_mul_cancel₀ _ (by positivity), R]

theorem R_limit :
    Tendsto (fun n => R G p n / (n:ℝ)^(ρ-3)) atTop (𝓝 (3*B/(3-ρ))) := by
  refine ratio_of_differences (R_zero hS hρ hp) (decays hρ) ?_ ?_
    (sub_pos.mpr hρ) (R_step_limit hS p) (power_step ρ)
  all_goals
    filter_upwards [eventually_gt_atTop 0] with n hn
    positivity

end PowerTail

/-- The cumulative scaling exponent and amplitude determine the leading
pressure-tail term, without a pointwise asymptotic for the Fejér squares. -/
theorem tail_power {G : ℕ → ℝ} {ρ B p : ℝ} (hρ : ρ < 3)
    (hS : Tendsto (fun n => S G n / (n:ℝ)^ρ) atTop (𝓝 B))
    (hp : Tendsto (fun k => seriesPartial G k 1) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(3-ρ) * (fillTail G 0 (n-1) 1 - p))
      atTop (𝓝 (B*ρ/(3-ρ))) := by
  have h := (PowerTail.R_limit hS hρ hp).sub (PowerTail.boundary hS)
  have he : 3*B/(3-ρ) - B = B*ρ/(3-ρ) := by
    have := sub_pos.mpr hρ
    field_simp
    ring
  rw [he] at h
  apply h.congr'
  filter_upwards with n
  rw [← sub_div, PowerTail.R, add_sub_cancel_right, show ρ-3 = -(3-ρ) by ring,
    Real.rpow_neg (Nat.cast_nonneg n), div_inv_eq_mul, mul_comm]

end IsingBounds
