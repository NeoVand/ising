import IsingBounds.ResponseKernel
import IsingBounds.UniformMag
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # The linear growth coefficient of the magnetic response -/
noncomputable section
open Finset Filter Topology
namespace IsingBounds

private theorem triangular_moment (n : ℕ) :
    (∑ j ∈ range (n-1), ((n:ℝ)-(j+1))*((j:ℝ)+1)) =
      ((n:ℝ)^3 - n)/6 := by
  have h (k : ℕ) : D (fun j => (j:ℝ)) k = k + ((k:ℝ)^3-k)/3 := by
    induction k using Nat.twoStepInduction with
    | zero => simp [D]
    | one => simp [D]
    | more k ih ih' =>
      rw [D_recurrence, ih, ih']
      push_cast
      ring
  have e := h n
  simp only [D, Nat.cast_add, Nat.cast_one] at e
  linarith

private theorem X_triangle_error (G : ℕ → ℝ) (m : ℝ) {n : ℕ} (hn : 0 < n) :
    |X G n/n - 2*m/3 * (1-(n:ℝ)⁻¹^2)| ≤
      4 * ((n:ℝ)⁻¹ * ∑ j ∈ range n, |D G (j+1)/((j:ℝ)+1) - m|) := by
  have he : 2*m/3 * (1-(n:ℝ)⁻¹^2) = 4/(n:ℝ)^3 *
      ∑ j ∈ range (n-1), ((n:ℝ)-(j+1))*((j:ℝ)+1)*m := by
    rw [← Finset.sum_mul, triangular_moment]
    field_simp
    ring
  rw [he, X, show ∀ x : ℝ, 4 / (n:ℝ)^2 * x / n = 4/(n:ℝ)^3 * x by
    intro x; field_simp, ← mul_sub, ← sum_sub_distrib, abs_mul,
    abs_of_pos (show (0:ℝ) < 4 / (n:ℝ)^3 by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (by positivity)) ?_
  rw [← mul_assoc 4, Finset.mul_sum, Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.sub_le n 1)) (fun _ _ _ => by positivity))
  apply Finset.sum_le_sum
  intro j hj
  have hj' : (j:ℝ)+1 ≤ n := by
    have := mem_range.mp hj
    exact_mod_cast (show j+1 ≤ n by omega)
  have he' : (n - ((j:ℝ)+1)) * D G (j+1) - (n - ((j:ℝ)+1)) * (j+1) * m =
      (n - ((j:ℝ)+1))*((j:ℝ)+1) * (D G (j+1) / ((j:ℝ)+1) - m) := by
    field_simp
  rw [he', abs_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hj') (by positivity)), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  field_simp
  nlinarith [Nat.cast_nonneg (α:=ℝ) j, sq_nonneg ((n:ℝ)-((j:ℝ)+1))]

theorem Stable.X_growth {b : ℕ → Box} {G : ℕ → ℝ} (h : Stable b G) :
    Tendsto (fun n : ℕ => X G n / n) atTop (𝓝 (2 * spontaneous G / 3)) := by
  have hr : Tendsto (fun j : ℕ => D G (j+1) / ((j:ℝ)+1)) atTop (𝓝 (spontaneous G)) := by
    simpa only [Nat.cast_add, Nat.cast_one, Function.comp_def] using
      h.fejer_limit.comp (tendsto_add_atTop_nat 1)
  have hc := (hr.sub (tendsto_const_nhds (x:=spontaneous G))).abs.cesaro
  have hz : Tendsto (fun n : ℕ => X G n/n - 2*spontaneous G/3 * (1-(n:ℝ)⁻¹^2))
      atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq, sub_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _))
      ((eventually_gt_atTop 0).mono fun _ hn => X_triangle_error G (spontaneous G) hn)
    simpa using hc.const_mul 4
  have hinv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  simpa using hz.add (((tendsto_const_nhds (x:=(1:ℝ))).sub (hinv.pow 2)).const_mul
    (2*spontaneous G/3))

end IsingBounds
