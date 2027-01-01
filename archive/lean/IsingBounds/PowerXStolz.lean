import IsingBounds.HighTempMean

/-! # First differences and the cumulative Fejér square -/
noncomputable section
open Filter Topology Finset
namespace IsingBounds

/-- A version of Stolz–Cesàro allowing an initial segment of arbitrary sign. -/
theorem stolz_atTop {A d : ℕ → ℝ} {c : ℝ}
    (ht : Tendsto d atTop atTop)
    (hd : ∀ᶠ n in atTop, 0 < d (n+1) - d n)
    (hl : Tendsto (fun n => (A (n+1) - A n) / (d (n+1) - d n)) atTop (𝓝 c)) :
    Tendsto (fun n => A n / d n) atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he' : 0 < ε/2 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((ht.eventually (eventually_gt_atTop 0)).and hd).and
      (Metric.tendsto_nhds.mp hl (ε/2) he'))
  have hbound : ∀ n, N ≤ n → |A n - d n * c| ≤
      |A N - d N * c| + (d n - d N) * (ε/2) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have h := (hN n hn).2
      have hp := (hN n hn).1.2
      rw [Real.dist_eq, div_sub' hp.ne', abs_div, abs_of_pos hp, div_lt_iff₀ hp] at h
      have hs := abs_add_le ((A (n+1) - A n) - (d (n+1) - d n) * c) (A n - d n * c)
      rw [show (A (n+1) - A n) - (d (n+1) - d n)*c + (A n - d n*c) =
        A (n+1) - d (n+1)*c by ring] at hs
      linarith only [hs, h, ih]
  filter_upwards [eventually_ge_atTop N,
    (ht.const_div_atTop |A N - d N * c|).eventually (gt_mem_nhds he')] with n hn heq
  have hn' : 0 < d n := (hN n hn).1.1
  have hN' : 0 < d N := (hN N le_rfl).1.1
  have hlt : |A N - d N*c| < ε/2 * d n := (div_lt_iff₀ hn').mp heq
  rw [Real.dist_eq, div_sub' hn'.ne', abs_div, abs_of_pos hn', div_lt_iff₀ hn']
  linarith only [hbound n hn, hlt, mul_pos hN' he]

/-- This identity fixes the index convention: Xₙ uses squares through order n−1. -/
theorem X_cumulative (G : ℕ → ℝ) (n : ℕ) :
    (n:ℝ)^2 * X G n = 4 * ∑ i ∈ range n, HighTemp.S G i := by
  have e (k : ℕ) : D (D G) k = k + 2 * ∑ i ∈ range k, HighTemp.S G i := by
    induction k with
    | zero => simp [D]
    | succ k ih =>
      rw [D_succ, ih, sum_range_succ (f := HighTemp.S G), Nat.cast_succ, HighTemp.S]
      ring
  by_cases hn : n = 0
  · simp [hn]
  have he := e n
  rw [D] at he
  rw [X]
  field_simp
  linarith only [he]

end IsingBounds
