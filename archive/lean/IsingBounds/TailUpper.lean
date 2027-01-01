import IsingBounds.Uniform
import IsingBounds.Response

/-!
# Upper error from the observed magnetic response

The same estimate holds at every fugacity. The finite quantity X uses
only n-2 moments, one fewer than the available input.
-/
noncomputable section
open Filter Finset Topology Set
namespace IsingBounds.Stable

variable {b : ℕ → Box} {G : ℕ → ℝ} (s : Stable b G)
include s

theorem D_le_mag {j : ℕ} (hj : 2 ≤ j) :
    D G j ≤ 2 * (j:ℝ) * bulkMag G ((j-1)/(j+1)) := by
  apply ge_of_tendsto ((s.magLimit (Response.at_scale hj)).const_mul (2*(j:ℝ)))
  filter_upwards [s.stablePrefix j] with L hL
  rw [← D_congr hL, Box.G, D_moment _ _ (b L).w_sum, Box.M, mag, mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (fejerD_le_poisson _ _ (by omega)) ((b L).w_nonneg _)

theorem D_tail {n j : ℕ} (hn : 2 ≤ n) (hj : n ≤ j) :
    D G j / j ≤ 2 * bulkMag G ((n-1)/(n+1)) := by
  have hj' := hn.trans hj
  have hpos : (0:ℝ) < j := by have : 0 < j := by omega
                              positivity
  have ht : ((n:ℝ)-1)/(n+1) ≤ ((j:ℝ)-1)/(j+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [show (n:ℝ) ≤ j by exact_mod_cast hj]
  apply (div_le_iff₀ hpos).mpr
  rw [mul_right_comm]
  exact (s.D_le_mag hj').trans (mul_le_mul_of_nonneg_left
    (s.magAntitone (Response.at_scale hn) (Response.at_scale hj') ht) (by positivity))

theorem raw_response {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    {p : ℝ} (hp : Tendsto (fun m => seriesPartial G m r) atTop (𝓝 p)) :
    |p - fillTail G 0 (n-1) r| ≤
      2 * bulkMag G ((n-1)/(n+1)) * seriesTail (n-1) r := by
  apply fillTail_error _ hr hp
  intro j hj
  rw [sub_zero, abs_of_nonneg (div_nonneg (s.bounds j).1 (Nat.cast_nonneg _))]
  exact s.D_tail hn (by omega)

theorem tail_upper {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    {p : ℝ} (hp : Tendsto (fun m => seriesPartial G m r) atTop (𝓝 p)) :
    fillTail G 0 (n-1) r - p ≤ 8 * X G n / (n:ℝ)^2 := by
  have hm := (s.magBounds (Response.at_scale hn)).1
  have hx := (s.X_bounds hn).1
  have hpos : 0 < n := by omega
  have ht := seriesTail_lt (n-1) hr
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel] at ht
  rw [← neg_sub]
  apply le_trans (neg_le_abs _)
  apply (s.raw_response hn hr hp).trans
  apply (mul_le_mul_of_nonneg_left ht.le (mul_nonneg (by norm_num) hm)).trans
  rw [le_div_iff₀ (by positivity)]
  field_simp
  linarith

end IsingBounds.Stable
