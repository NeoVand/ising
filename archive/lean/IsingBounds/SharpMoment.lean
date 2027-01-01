import IsingBounds.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Mass and second moment of a complementary profile

Pairing s with 1-s reduces both estimates to the left half-interval.
The hypotheses allow arbitrary endpoint values of the profile.
-/
noncomputable section
open MeasureTheory Set
namespace IsingBounds.Sharp

private theorem pair {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    (∫ s in (0:ℝ)..1, f s) = ∫ s in (0:ℝ)..1/2, f s + f (1-s) := by
  have h : (0:ℝ) ≤ 1/2 := by norm_num
  have h' : (1:ℝ)/2 ≤ 1 := by norm_num
  have hL : IntervalIntegrable f volume 0 (1/2) := by
    apply hf.mono_set
    rw [uIcc_of_le h, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right h'
  have hR : IntervalIntegrable f volume (1/2) 1 := by
    apply hf.mono_set
    rw [uIcc_of_le h', uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_left h
  have hS : IntervalIntegrable (fun s => f (1-s)) volume 0 (1/2) := by
    simpa only [sub_self, show (1:ℝ)-1/2=1/2 by norm_num] using hR.symm.comp_sub_left 1
  rw [intervalIntegral.integral_add hL hS, intervalIntegral.integral_comp_sub_left f,
    show (1:ℝ)-1/2=1/2 by norm_num, sub_zero, intervalIntegral.integral_add_adjacent_intervals hL hR]

theorem mass {a : ℝ → ℝ} (ha : IntervalIntegrable a volume 0 1)
    (hsym : ∀ s ∈ Ioo (0:ℝ) 1, a s + a (1-s) = 1) :
    (∫ s in (0:ℝ)..1, a s) = 1/2 := by
  rw [pair ha]
  calc
    _ = ∫ _ in (0:ℝ)..1/2, (1:ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro s hs
      exact hsym s ⟨hs.1, hs.2.trans (by norm_num)⟩
    _ = _ := by simp

theorem second_moment {a : ℝ → ℝ} (ha : IntervalIntegrable a volume 0 1)
    (hsym : ∀ s ∈ Ioo (0:ℝ) 1, a s + a (1-s) = 1)
    (hlin : ∀ s ∈ Ioo (0:ℝ) 1, 1-a s ≤ 7/5*s) :
    (∫ s in (0:ℝ)..1, a s * s^2) ≤ 1/10 := by
  have hf : IntervalIntegrable (fun s => a s * s^2) volume 0 1 :=
    ha.mul_continuousOn (by fun_prop)
  have h : (0:ℝ) ≤ 1/2 := by norm_num
  have h' : (1:ℝ)/2 ≤ 1 := by norm_num
  have hL : IntervalIntegrable a volume 0 (1/2) := by
    apply ha.mono_set
    rw [uIcc_of_le h, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right h'
  have hR : IntervalIntegrable (fun s => a (1-s)) volume 0 (1/2) := by
    have he : IntervalIntegrable (fun s => a (1-s)) volume 0 1 := by
      simpa only [sub_self, sub_zero] using ha.symm.comp_sub_left 1
    apply he.mono_set
    rw [uIcc_of_le h, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right h'
  have hg : IntervalIntegrable (fun s : ℝ => 7/5*s) volume 0 (1/2) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hk : IntervalIntegrable (fun s : ℝ => 9/5*s^2) volume 0 (1/2) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [pair hf]
  calc
    _ ≤ ∫ s in (0:ℝ)..1/2, 7/5*s - 9/5*s^2 := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo h
        ((hL.mul_continuousOn (by fun_prop)).add (hR.mul_continuousOn (by fun_prop))) (hg.sub hk)
      intro s hs
      have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨hs.1, hs.2.trans_le h'⟩
      have hc : 0 ≤ 1-2*s := by linarith [hs.2]
      have he : a (1-s) = 1-a s := by linarith [hsym s hs']
      rw [he]
      linarith only [mul_le_mul_of_nonneg_left (hlin s hs') hc]
    _ = _ := by
      rw [intervalIntegral.integral_sub hg hk, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_pow, integral_id]
      norm_num

/-- The low frequency estimate holds globally, but is used only for |x| ≤ 3. -/
theorem cosine_bound {a : ℝ → ℝ} (ha : IntervalIntegrable a volume 0 1)
    (ha0 : ∀ s ∈ Ioo (0:ℝ) 1, 0 ≤ a s)
    (hsym : ∀ s ∈ Ioo (0:ℝ) 1, a s + a (1-s) = 1)
    (hlin : ∀ s ∈ Ioo (0:ℝ) 1, 1-a s ≤ 7/5*s) (x : ℝ) :
    1/2-x^2/20 ≤ ∫ s in (0:ℝ)..1, a s * Real.cos (s*x) := by
  have hf : IntervalIntegrable (fun s => a s * s^2) volume 0 1 :=
    ha.mul_continuousOn (by fun_prop)
  calc
    _ ≤ ∫ s in (0:ℝ)..1, a s - x^2/2 * (a s * s^2) := by
      rw [intervalIntegral.integral_sub ha (hf.const_mul _),
        intervalIntegral.integral_const_mul, mass ha hsym]
      linarith only [mul_le_mul_of_nonneg_left (second_moment ha hsym hlin) (sq_nonneg x)]
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
        (ha.sub (hf.const_mul _)) (ha.mul_continuousOn (by fun_prop))
      intro s hs
      linarith only [mul_le_mul_of_nonneg_left
        (Real.one_sub_sq_div_two_le_cos (x := s*x)) (ha0 s hs)]

end IsingBounds.Sharp
