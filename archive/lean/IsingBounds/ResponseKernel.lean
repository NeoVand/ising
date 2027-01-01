import IsingBounds.Fejer

/-!
# The magnetic-response kernel

The weighted sum is defined even where the quotient by sin²(θ/2) would
be singular. Its increments along the dyadic subsequence are squares.
-/
noncomputable section
open Finset
namespace IsingBounds

/-- Response from the first `n-2` nonconstant moments. -/
def X (G : ℕ → ℝ) (n : ℕ) : ℝ :=
  4 / (n:ℝ)^2 * ∑ j ∈ range (n-1), ((n:ℝ)-(j+1))*D G (j+1)

namespace Response

/-- Squared sine of the half-angle, written without a square root. -/
def v (θ : ℝ) := (1 - Real.cos θ) / 2

/-- Pointwise kernel for the response. -/
def J (θ : ℝ) (n : ℕ) : ℝ :=
  4 / (n:ℝ)^2 * ∑ j ∈ range (n-1), ((n:ℝ)-(j+1))*fejerD θ (j+1)

theorem v_nonneg (θ : ℝ) : 0 ≤ v θ :=
  div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by norm_num)

theorem v_le_one (θ : ℝ) : v θ ≤ 1 := by
  unfold v
  linarith [Real.neg_one_le_cos θ]

private theorem linear_sum (n : ℕ) :
    2 * ∑ j ∈ range (n-1), ((n:ℝ) - (j+1)) = (n:ℝ)^2 - n := by
  have h (k : ℕ) : D (fun _ => 1) k = (k:ℝ)^2 := by
    induction k using Nat.twoStepInduction with
    | zero => simp [D]
    | one => simp [D]
    | more k ih ih' =>
      rw [D_recurrence, ih, ih']
      push_cast
      ring
  simpa only [D, mul_one, eq_sub_iff_add_eq, add_comm] using h n

theorem quadratic_sum (n : ℕ) :
    (∑ j ∈ range (n-1), ((n:ℝ)-(j+1))*((j:ℝ)+1)^2) = (n:ℝ)^2 * (n^2-1)/12 := by
  have h (k : ℕ) : D (fun j => (j:ℝ)^2) k = k + (k:ℝ)^2 * (k^2-1)/6 := by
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

theorem fejerD_v (θ : ℝ) (n : ℕ) :
    2 * v θ * fejerD θ n = 1 - Real.cos ((n:ℝ) * θ) := by
  rw [show 2 * v θ = 1 - Real.cos θ by unfold v; ring, fejerD_identity]

theorem identity (θ : ℝ) {n : ℕ} (hn : 0 < n) :
    v θ * J θ n = 1 - fejerD θ n / (n:ℝ)^2 := by
  have h :
      2 * v θ * (∑ j ∈ range (n-1), ((n:ℝ)-(j+1))*fejerD θ (j+1)) =
      (∑ j ∈ range (n-1), ((n:ℝ)-(j+1))) -
      ∑ j ∈ range (n-1), ((n:ℝ)-(j+1))*Real.cos (((j+1:ℕ):ℝ)*θ) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [mul_left_comm, fejerD_v, mul_sub, mul_one]
  unfold J
  rw [fejerD, D]
  field_simp
  linear_combination 2 * h + linear_sum n

theorem J_nonneg (θ : ℝ) (n : ℕ) : 0 ≤ J θ n := by
  apply mul_nonneg (by positivity)
  apply sum_nonneg
  intro j hj
  have := mem_range.mp hj
  exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (show j+1 ≤ n by omega)))
    (fejerD_nonneg _ _)

theorem J_le (θ : ℝ) {n : ℕ} (hn : 0 < n) : J θ n ≤ ((n:ℝ)^2-1)/3 := by
  calc
    _ ≤ 4 / (n:ℝ)^2 * (∑ j ∈ range (n-1), ((n:ℝ)-(j+1))*((j:ℝ)+1)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro j hj
      have := mem_range.mp hj
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr
        (show (j:ℝ)+1 ≤ n by exact_mod_cast (show j+1 ≤ n by omega)))
      simpa only [Nat.cast_add, Nat.cast_one] using fejerD_le_sq θ (j+1)
    _ = _ := by rw [quadratic_sum]; field_simp; ring

private theorem fejerD_at_zero {θ : ℝ} (hv : v θ = 0) (n : ℕ) :
    fejerD θ n = (n:ℝ)^2 := by
  have hc : Real.cos θ = 1 := by unfold v at hv; linarith
  induction n using Nat.twoStepInduction with
  | zero => simp [fejerD, D]
  | one => simp [fejerD, D]
  | more k ih ih' =>
    rw [fejerD_rec, hc, ih, ih']
    push_cast
    ring

theorem J_at_zero {θ : ℝ} (hv : v θ = 0) {n : ℕ} (hn : 0 < n) :
    J θ n = ((n:ℝ)^2-1)/3 := by
  simp only [J, fejerD_at_zero hv, Nat.cast_add, Nat.cast_one, quadratic_sum]
  field_simp
  ring

/-- Each doubling adds exactly the square of the normalized Fejér kernel. -/
theorem dyadic (θ : ℝ) {n : ℕ} (hn : 0 < n) :
    J θ (2*n) - J θ n = (fejerD θ n / (n:ℝ))^2 := by
  have h2 : 0 < 2*n := by omega
  by_cases hv : v θ = 0
  · rw [J_at_zero hv h2, J_at_zero hv hn, fejerD_at_zero hv]
    push_cast
    field_simp
    ring
  have h := fejerD_v θ (2*n)
  have hc : Real.cos ((n:ℝ)*θ) = 1 - 2*v θ*fejerD θ n := by linarith [fejerD_v θ n]
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc 2 (n:ℝ) θ, Real.cos_two_mul, hc] at h
  have hd : fejerD θ (2*n) = 4*fejerD θ n - 4*v θ*(fejerD θ n)^2 := by
    apply mul_left_cancel₀ hv
    linear_combination h / 2
  apply mul_left_cancel₀ hv
  rw [mul_sub, identity θ h2, identity θ hn, hd, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

end Response
end IsingBounds
