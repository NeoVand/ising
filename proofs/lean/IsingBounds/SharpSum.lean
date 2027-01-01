import IsingBounds.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrating a Fourier deficit

A global minimum of the Fourier series is bounded above by its average
against any probability density. A special choice of cosine transform
splits that average into a finite sum and a signed curvature term.
-/

open MeasureTheory Finset
noncomputable section

namespace IsingBounds.Sharp

/-- The coefficient at zero is zero by the convention for division in Lean. -/
def coeff (G : ℕ → ℝ) (r : ℝ) (j : ℕ) := G j * r^j / (j : ℝ)

/-- Averaging preserves the lower bound, with termwise integration justified
by domination by the density times the absolute coefficient sum. -/
theorem average_lower (w : ℝ → ℝ) (b : ℕ → ℝ) (n : ℕ)
    (hw : Integrable w) (hw0 : ∀ x, 0 ≤ w x) (hw1 : (∫ x, w x) = 1)
    (hb : Summable fun j : ℕ => |b j|)
    (hmin : ∀ x : ℝ, (∑' j, b j) ≤ ∑' j : ℕ, b j * Real.cos ((j:ℝ)*x/n)) :
    (∑' j, b j) ≤ ∑' j : ℕ, b j * (∫ x, w x * Real.cos ((j:ℝ)*x/n)) := by
  let F : ℕ → ℝ → ℝ := fun j x => b j * (w x * Real.cos ((j:ℝ)*x/n))
  have hbound : ∀ j x, ‖F j x‖ ≤ |b j| * w x := by
    intro j x
    simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 x)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (hw0 x) (Real.abs_cos_le_one _)) (abs_nonneg _)
  have hint : ∀ j, Integrable (F j) := by
    intro j
    have hm : Continuous (fun x : ℝ => Real.cos ((j:ℝ)*x/n)) := by fun_prop
    exact (hw.const_mul |b j|).mono'
      (aestronglyMeasurable_const.mul (hw.1.mul hm.aestronglyMeasurable))
      (Filter.Eventually.of_forall (hbound j))
  have hnorm : Summable fun j => ∫ x, ‖F j x‖ := by
    refine hb.of_norm_bounded fun j => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have h := integral_mono (hint j).norm (hw.const_mul |b j|) (hbound j)
    rwa [integral_const_mul, hw1, mul_one] at h
  have hi : Integrable (fun x => ∑' j, F j x) := by
    apply (hw.mul_const (∑' j, |b j|)).mono'
      (AEStronglyMeasurable.tsum fun j => (hint j).1)
    refine Filter.Eventually.of_forall fun x => ?_
    have hsb := hb.mul_right (w x)
    have hsf : Summable fun j => ‖F j x‖ :=
      hsb.of_norm_bounded fun j => by rw [norm_norm]; exact hbound j x
    have he := hsf.tsum_le_tsum (fun j => hbound j x) hsb
    rw [tsum_mul_right, mul_comm] at he
    exact (norm_tsum_le_tsum_norm hsf).trans he
  have hle : (fun x => w x * (∑' j, b j)) ≤ (fun x => ∑' j, F j x) := by
    intro x
    dsimp only [F]
    simp_rw [mul_left_comm (b _) (w x), tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hmin x) (hw0 x)
  have h := integral_mono (hw.mul_const (∑' j, b j)) hi hle
  rw [integral_mul_const, hw1, one_mul, ← integral_tsum_of_summable_integral_norm hint hnorm] at h
  simpa only [F, integral_const_mul] using h

/-- The cubic profile contributes a nonpositive curvature correction.
Consequently the first n−1 moments bound the negative of the pressure. -/
theorem pressure_lower (w : ℝ → ℝ) (G : ℕ → ℝ) (r : ℝ) (n : ℕ) (a : ℕ → ℝ) (q c : ℝ)
    (hw : Integrable w) (hw0 : ∀ x, 0 ≤ w x) (hw1 : (∫ x, w x) = 1)
    (ha : ∀ j, n ≤ j → a j = 0) (hc : 0 ≤ c)
    (hf : ∀ j : ℕ, 1 ≤ j →
      (∫ x, w x * Real.cos ((j:ℝ)*x/n)) = a j + c*(j:ℝ)^3*q^j)
    (hb : Summable fun j : ℕ => |coeff G r j|)
    (hmin : ∀ x : ℝ, (∑' j, coeff G r j) ≤ ∑' j : ℕ, coeff G r j * Real.cos ((j:ℝ)*x/n))
    (hgs : Summable fun j : ℕ => (j:ℝ)^2 * G j * (r*q)^j)
    (hg : (∑' j : ℕ, (j:ℝ)^2 * G j * (r*q)^j) ≤ 0) :
    (∑' j, coeff G r j) ≤ ∑ j ∈ range n, coeff G r j * a j := by
  have hfin : HasSum (fun j => coeff G r j * a j) (∑ j ∈ range n, coeff G r j * a j) := by
    refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
    simp [ha j (le_of_not_gt (mt mem_range.mpr hj))]
  have he : ∀ j : ℕ, coeff G r j * (∫ x, w x * Real.cos ((j:ℝ)*x/n)) =
      coeff G r j * a j + c * ((j:ℝ)^2 * G j * (r*q)^j) := by
    intro j
    by_cases hj : j = 0
    · simp [hj, coeff]
    have hj' : (j:ℝ) ≠ 0 := by exact_mod_cast hj
    rw [hf j (Nat.one_le_iff_ne_zero.mpr hj), mul_pow]
    unfold coeff
    field_simp
  have h := average_lower w (coeff G r) n hw hw0 hw1 hb hmin
  simp_rw [he] at h
  rw [(hfin.add (hgs.hasSum.mul_left c)).tsum_eq] at h
  exact h.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hc hg))

end IsingBounds.Sharp
