import IsingBounds.Derivative
import IsingBounds.TailLower
import IsingBounds.TailUpper
import IsingBounds.TailExponent
import IsingBounds.Phase
import IsingBounds.Resolution

/-!
# The pressure error, the response and the magnetic exponent on cubic tori

All quantities here refer to the same thermodynamic limit of the spin sum.
The exponent equivalences do not assume existence of a scaling law.
-/
noncomputable section
open Filter Topology Set
namespace IsingBounds.Torus

def moments (K : ℝ) := Local.localG (Real.exp (-2*K))
def raw (K : ℝ) (n : ℕ) := 3*K + fillTail (moments K) 0 (n-1) 1
def error (K : ℝ) (n : ℕ) := raw K n - bulk K 0

theorem zero_series_limit (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun m => seriesPartial (moments K) m 1) atTop (𝓝 (bulk K 0 - 3*K)) := by
  apply (cubes_cubicFamily K hK).stable.series_limit (by simp)
  refine ((pressure_tendsto K 0 hK).sub_const (3*K)).congr' ?_
  filter_upwards with L
  simp only [pressure_eq K 0 hK L, abs_zero, mul_zero, Real.exp_zero, add_zero,
    add_sub_cancel_left]

/-- A certificate for the actual positive-series error from the same data. -/
theorem pressure_response (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (hn : 2 ≤ n) :
    X (moments K) n / (32*(n:ℝ)^2) ≤ error K n ∧
    error K n ≤ 8 * X (moments K) n / (n:ℝ)^2 := by
  have s := (cubes_cubicFamily K hK).stable
  have hp := zero_series_limit K hK
  rw [error, raw, add_comm (3*K), ← sub_sub_eq_add_sub]
  exact ⟨s.tail_lower hp hn, s.tail_upper hn (by simp) hp⟩

theorem error_pos (K : ℝ) (hK : 0 ≤ K) {n : ℕ} (hn : 2 ≤ n) :
    0 < error K n :=
  (cubes_cubicFamily K hK).stable.tail_pos (by norm_num : (0:ℝ)<32)
    (pressure_response K hK) hn

theorem mag_eq (K : ℝ) (hK : 0 ≤ K) {h : ℝ} (hh : 0 < h) :
    deriv (bulk K) h = fieldMag (moments K) h :=
  (bulk_derivative K hK hh).deriv

theorem exponent_laws (K : ℝ) (hK : 0 ≤ K) (a : ℝ) :
    let magnetic := Tendsto (fun h => Real.log (deriv (bulk K) h)/Real.log h)
      (𝓝[>] 0) (𝓝 a)
    (magnetic ↔ Tendsto (fun k : ℕ =>
      Real.log (X (moments K) (2^k)) / ((k:ℝ)*Real.log 2)) atTop (𝓝 (1-a))) ∧
    (magnetic ↔ Tendsto (fun k : ℕ =>
      -Real.log (error K (2^k)) / ((k:ℝ)*Real.log 2)) atTop (𝓝 (1+a))) := by
  have s := (cubes_cubicFamily K hK).stable
  have e : (fun h => Real.log (deriv (bulk K) h)/Real.log h) =ᶠ[𝓝[>] (0:ℝ)]
      (fun h => Real.log (fieldMag (moments K) h)/Real.log h) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [mag_eq K hK hh]
  dsimp only
  rw [tendsto_congr' e]
  exact ⟨s.exponent_iff a, s.tail_exponent_iff (by norm_num : (0:ℝ) < 32)
    (pressure_response K hK) a⟩

end IsingBounds.Torus
