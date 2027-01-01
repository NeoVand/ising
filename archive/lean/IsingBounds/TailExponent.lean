import IsingBounds.PhaseExponent

/-!
# Pressure-tail exponents from the dyadic response

A two-sided comparison with Xₙ/n² suffices. No hypothesis of regular
variation, and no prior existence of either exponent, is needed.
-/
noncomputable section
open Filter Topology Finset
namespace IsingBounds.Stable
open Scale

variable {b : ℕ → Box} {G : ℕ → ℝ} (s : Stable b G)
include s

theorem X_pos {n : ℕ} (hn : 2 ≤ n) : 0 < X G n := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  apply mul_pos (by positivity)
  apply sum_pos'
  · intro j hj
    have := mem_range.mp hj
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (show j+1 ≤ n by omega)))
      (s.bounds _).1
  · refine ⟨0, mem_range.mpr (by omega), ?_⟩
    simp [D]
    linarith

variable {E : ℕ → ℝ} {C : ℝ} (hc : 0 < C)
    (he : ∀ n : ℕ, 2 ≤ n → X G n / (C*(n:ℝ)^2) ≤ E n ∧ E n ≤ 8*X G n/(n:ℝ)^2)
include hc he

theorem tail_pos {n : ℕ} (hn : 2 ≤ n) : 0 < E n := by
  have := s.X_pos hn
  have : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact lt_of_lt_of_le (by positivity) (he n hn).1

theorem tail_log_comp {k : ℕ} (hk : 1 ≤ k) :
    -Real.log 8 ≤ -Real.log (E (2^k)) - (2*d k - Real.log (X G (2^k))) ∧
    -Real.log (E (2^k)) - (2*d k - Real.log (X G (2^k))) ≤ Real.log C := by
  have hn : 2 ≤ (2:ℕ)^k := by simpa using pow_le_pow_right₀ (show (1:ℕ) ≤ 2 by decide) hk
  have hx := s.X_pos hn
  have h := he _ hn
  push_cast at h
  have hl := Real.log_le_log (by positivity) h.1
  have hu := Real.log_le_log (s.tail_pos hc he hn) h.2
  rw [Real.log_div hx.ne' (by positivity), Real.log_mul hc.ne' (by positivity),
    Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hl
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hx.ne',
    Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hu
  unfold d
  constructor <;> linarith

theorem tail_log_error :
    Tendsto (fun k : ℕ => -Real.log (E (2^k)) / d k -
      (2 - Real.log (X G (2^k)) / d k)) atTop (𝓝 0) := by
  refine (d_top.const_div_atTop (-Real.log 8)).squeeze' (d_top.const_div_atTop (Real.log C)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, d_top.eventually (eventually_gt_atTop 0)] with k hk hd
    have h : 0 < d k := hd
    rw [show (2:ℝ) - Real.log (X G (2^k)) / d k = (2*d k - Real.log (X G (2^k))) / d k by field_simp, ← sub_div]
    exact div_le_div_of_nonneg_right (s.tail_log_comp hc he hk).1 h.le
  · filter_upwards [eventually_ge_atTop 1, d_top.eventually (eventually_gt_atTop 0)] with k hk hd
    have h : 0 < d k := hd
    rw [show (2:ℝ) - Real.log (X G (2^k)) / d k = (2*d k - Real.log (X G (2^k))) / d k by field_simp, ← sub_div]
    exact div_le_div_of_nonneg_right (s.tail_log_comp hc he hk).2 h.le

/-- Recover the magnetic exponent from a dyadic tail, in either direction. -/
theorem tail_exponent_iff (a : ℝ) :
    Tendsto (fun h => Real.log (fieldMag G h) / Real.log h) (𝓝[>] 0) (𝓝 a) ↔
    Tendsto (fun k : ℕ => -Real.log (E (2^k)) / ((k:ℝ)*Real.log 2)) atTop (𝓝 (1+a)) := by
  rw [s.exponent_iff a]
  have e := s.tail_log_error hc he
  constructor
  · intro h
    have ht := e.add ((tendsto_const_nhds (x := (2:ℝ))).sub h)
    simpa [d, show 2-(1-a) = 1+a by ring] using ht
  · intro h
    have ht := (tendsto_const_nhds (x := (2:ℝ))).sub (h.sub e)
    simpa [d, show 2-(1+a) = 1-a by ring] using ht

end IsingBounds.Stable
