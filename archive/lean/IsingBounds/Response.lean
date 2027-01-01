import IsingBounds.ResponseCompare
import IsingBounds.UniformMag

/-!
# Dyadic increments and field resolution of the response

Both assertions are proved first for a finite spectrum. Stabilization transfers
the exact identity at each scale, while the field comparison uses convergence
of positive-field finite-volume magnetizations.
-/
noncomputable section
open Finset Filter Topology
namespace IsingBounds

section Finite
variable {ι : Type} [Fintype ι] (w θ : ι → ℝ)

theorem X_moment (hs : ∑ i, w i = 1) (n : ℕ) :
    X (moment w θ) n = ∑ i, w i * Response.J (θ i) n := by
  unfold X Response.J
  simp_rw [D_moment w θ hs, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem X_dyadic (hs : ∑ i, w i = 1) {n : ℕ} (hn : 0 < n) :
    X (moment w θ) (2*n) - X (moment w θ) n =
    ∑ i, w i * (fejerD (θ i) n / (n:ℝ))^2 := by
  rw [X_moment w θ hs, X_moment w θ hs, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← mul_sub, Response.dyadic _ hn]

theorem X_bounds (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) {n : ℕ} (hn : 2 ≤ n) :
    (n:ℝ)/4 * mag w θ ((n-1)/(n+1)) ≤ X (moment w θ) n ∧
    X (moment w θ) n ≤ 4*(n:ℝ)/3 * mag w θ ((n-1)/(n+1)) := by
  rw [X_moment w θ hs, mag, mul_sum, mul_sum]
  constructor <;> apply sum_le_sum <;> intro i _
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (Response.bounds (θ i) hn).1 (hw i)
  · rw [mul_left_comm (4*(n:ℝ)/3)]
    exact mul_le_mul_of_nonneg_left (Response.bounds (θ i) hn).2 (hw i)

end Finite

theorem X_congr {G H : ℕ → ℝ} {n : ℕ} (h : ∀ j < n, G j = H j) :
    X G n = X H n := by
  unfold X
  congr 1
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [D_congr (G := G) (H := H) (n := j+1) (fun i hi => h i (by omega))]

namespace Stable
variable {b : ℕ → Box} {G : ℕ → ℝ} (h : Stable b G)
include h

theorem X_eventually (n : ℕ) : ∀ᶠ L in atTop, X (b L).G n = X G n := by
  filter_upwards [h.stablePrefix n] with L hL
  exact X_congr hL

/-- Every sufficiently large volume represents the exact bulk increment. -/
theorem X_dyadic {n : ℕ} (hn : 0 < n) :
    ∀ᶠ L in atTop, X G (2*n) - X G n =
      ∑ i, (b L).w i * (fejerD ((b L).angle i) n / (n:ℝ))^2 := by
  filter_upwards [h.X_eventually (2*n), h.X_eventually n] with L h₂ h₁
  rw [← h₂, ← h₁]
  exact IsingBounds.X_dyadic (b L).w (b L).angle (b L).w_sum hn

theorem X_le_double {n : ℕ} (hn : 0 < n) : X G n ≤ X G (2*n) := by
  obtain ⟨L,hL⟩ := (h.X_dyadic hn).exists
  rw [← sub_nonneg, hL]
  exact sum_nonneg (fun i _ => mul_nonneg ((b L).w_nonneg i) (sq_nonneg _))

theorem X_dyadic_mono : Monotone (fun k : ℕ => X G (2^k)) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [pow_succ']
  exact h.X_le_double (by positivity)

theorem X_bounds {n : ℕ} (hn : 2 ≤ n) :
    (n:ℝ)/4 * bulkMag G ((n-1)/(n+1)) ≤ X G n ∧
    X G n ≤ 4*(n:ℝ)/3 * bulkMag G ((n-1)/(n+1)) := by
  have hm := h.magLimit (Response.at_scale hn)
  constructor
  · apply le_of_tendsto (hm.const_mul ((n:ℝ)/4))
    filter_upwards [h.X_eventually n] with L hL
    rw [← hL]
    exact (IsingBounds.X_bounds (b L).w (b L).angle (b L).w_nonneg (b L).w_sum hn).1
  · apply ge_of_tendsto (hm.const_mul (4*(n:ℝ)/3))
    filter_upwards [h.X_eventually n] with L hL
    rw [← hL]
    exact (IsingBounds.X_bounds (b L).w (b L).angle (b L).w_nonneg (b L).w_sum hn).2

end Stable
end IsingBounds
