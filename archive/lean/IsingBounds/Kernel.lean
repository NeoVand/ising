import IsingBounds.Basic

/-!
# A finite Fourier filter for the magnetization

The shifted cosine recurrence telescopes the two halves of the filter. This
gives a pointwise Poisson-kernel identity, followed by a weighted bound that
only uses the first `n - 1` moments of a finite probability measure.
-/

noncomputable section
open Finset

namespace IsingBounds

private def harmonic (θ : ℝ) (k : ℕ) := Real.cos ((k : ℝ) * θ)

private lemma harmonic_step (θ : ℝ) (m : ℕ) :
    harmonic θ (m + 2) = 2 * harmonic θ (m + 1) * Real.cos θ - harmonic θ m := by
  unfold harmonic
  push_cast
  rw [Real.two_mul_cos_mul_cos,
    show ((m : ℝ) + 1) * θ - θ = (m : ℝ) * θ by ring,
    show ((m : ℝ) + 1) * θ + θ = ((m : ℝ) + 2) * θ by ring]
  ring

private lemma forward_sum (t θ : ℝ) (m : ℕ) :
    (1 - 2*t*Real.cos θ + t^2) *
      (∑ j ∈ range m, harmonic θ (j+1) * t^(j+1)) =
      t*Real.cos θ - t^2 - t^(m+1)*harmonic θ (m+1) + t^(m+2)*harmonic θ m := by
  induction m with
  | zero => simp [harmonic]
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih, harmonic_step]
    simp only [pow_succ]
    ring

private lemma backward_sum (t θ : ℝ) (m : ℕ) :
    (1 - 2*t*Real.cos θ + t^2) *
      (∑ j ∈ range m, harmonic θ (j+1) * t^(2*(m+1)-(j+1))) =
      t^(2*(m+1)) * (t*Real.cos θ - 1) -
      t^(m+3)*harmonic θ (m+1) + t^(m+2)*harmonic θ m := by
  induction m with
  | zero => simp [harmonic]; ring
  | succ m ih =>
    have shift :
        (∑ j ∈ range m, harmonic θ (j+1) * t^(2*(m+1+1)-(j+1))) =
        (∑ j ∈ range m, harmonic θ (j+1) * t^(2*(m+1)-(j+1))) * t^2 := by
      rw [sum_mul]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      rw [show 2*(m+1+1)-(j+1) = (2*(m+1)-(j+1))+2 by omega, pow_add, mul_assoc]
    rw [sum_range_succ, shift, mul_add, ← mul_assoc, ih, harmonic_step,
        show 2*(m+1+1)-(m+1) = m+3 by omega,
        show 2*(m+1+1) = 2*(m+1)+2 by omega]
    simp only [pow_succ]
    ring

private lemma filter_poly (t θ : ℝ) (n : ℕ) (hn : 0 < n) :
    (1 - 2*t*Real.cos θ + t^2) *
      (1 - t^(2*n) + 2 * ∑ j ∈ range (n-1),
        harmonic θ (j+1) * (t^(j+1)-t^(2*n-(j+1)))) =
    (1-t^2) * (1-2*t^n*harmonic θ n + (t^n)^2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.succ_sub_one, mul_sub (harmonic θ _), sum_sub_distrib]
  rw [mul_add, mul_left_comm _ (2 : ℝ), mul_sub _ (∑ j ∈ range m,
    harmonic θ (j+1) * t^(j+1)) _, forward_sum, backward_sum]
  simp only [Nat.succ_eq_add_one, pow_succ]
  ring

private lemma kernel_denom_pos (t θ : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    0 < 1 - 2*t*Real.cos θ + t^2 := by
  nlinarith [mul_nonneg ht.le (sub_nonneg.mpr (Real.cos_le_one θ)),
    sq_pos_of_ne_zero (sub_ne_zero.mpr ht1.ne)]

/-- The finite filter is the Poisson kernel times a nonnegative multiplier. -/
theorem filt_single (θ : ℝ) (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    filt (fun k => Real.cos ((k : ℝ) * θ)) n t =
    poisson t θ * ((1 - 2*t^n*Real.cos ((n : ℝ) * θ) + (t^n)^2) / (1 + t^n)^2) := by
  unfold filt poisson
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  refine congrArg (· / (1 + t^n)^2) ?_
  rw [eq_div_iff (kernel_denom_pos t θ ht ht1).ne', mul_comm]
  exact filter_poly t θ n hn

/-- A mass-one mixture of angular spectra is filtered by averaging the
single-angle filters. This step does not require positivity of the weights. -/
theorem filt_moment {ι : Type} [Fintype ι] (w θ : ι → ℝ) (hs : ∑ i, w i = 1)
    (n : ℕ) (t : ℝ) :
    filt (moment w θ) n t =
    ∑ i, w i * filt (fun k => Real.cos ((k : ℝ) * θ i)) n t := by
  unfold filt moment
  simp_rw [← mul_div_assoc, div_eq_mul_inv]
  rw [← sum_mul]
  refine congrArg (· * ((1 + t^n)^2)⁻¹) ?_
  simp only [mul_add, sum_add_distrib]
  rw [← sum_mul, hs, one_mul]
  congr 1
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

private lemma filter_loss (θ : ℝ) (n : ℕ) (hn : 0 < n)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    let b := filt (fun k => Real.cos ((k : ℝ) * θ)) n t
    0 ≤ poisson t θ - b ∧
    poisson t θ - b ≤ poisson t θ * (4*t^n/(1+t^n)^2) := by
  dsimp only
  rw [filt_single θ n hn t ht ht1]
  have hp : 0 ≤ poisson t θ :=
    div_nonneg (by nlinarith) (kernel_denom_pos t θ ht ht1).le
  have e : poisson t θ - poisson t θ *
      ((1 - 2*t^n*Real.cos ((n : ℝ) * θ) + (t^n)^2) / (1+t^n)^2) =
      poisson t θ * (2*t^n*(1+Real.cos ((n : ℝ) * θ))/(1+t^n)^2) := by
    have hpos : 0 < 1 + t^n := by positivity
    field_simp
    ring
  rw [e]
  have hcos : 0 ≤ 1 + Real.cos ((n : ℝ)*θ) := by
    linarith [Real.neg_one_le_cos ((n : ℝ)*θ)]
  refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ hp⟩
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  nlinarith [mul_nonneg (pow_nonneg ht.le n) (sub_nonneg.mpr (Real.cos_le_one ((n : ℝ)*θ)))]

/-- Relative error bound before using the physical magnetization bound. -/
theorem filt_bounds_relative {ι : Type} [Fintype ι] (w θ : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (n : ℕ) (hn : 0 < n)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    0 ≤ mag w θ t - filt (moment w θ) n t ∧
    mag w θ t - filt (moment w θ) n t ≤ mag w θ t * (4*t^n/(1+t^n)^2) := by
  rw [filt_moment w θ hs]
  unfold mag
  rw [← sum_sub_distrib, sum_mul]
  constructor
  · refine sum_nonneg fun i _ => ?_
    rw [← mul_sub]
    exact mul_nonneg (hw i) (filter_loss (θ i) n hn t ht ht1).1
  · refine sum_le_sum fun i _ => ?_
    rw [← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (filter_loss (θ i) n hn t ht ht1).2 (hw i)

/-- Uniform error bound for a normalized spectrum of magnetization at most one. -/
theorem filt_bounds {ι : Type} [Fintype ι] (w θ : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t)
    (ht1 : t < 1) (hm : mag w θ t ≤ 1) :
    0 ≤ mag w θ t - filt (moment w θ) n t ∧
    mag w θ t - filt (moment w θ) n t ≤ 4*t^n/(1+t^n)^2 := by
  obtain ⟨hlo, hhi⟩ := filt_bounds_relative w θ hw hs n hn t ht ht1
  exact ⟨hlo, hhi.trans (mul_le_of_le_one_left (by positivity) hm)⟩

end IsingBounds
