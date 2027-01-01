import IsingBounds.HighTemp
import IsingBounds.PressureLaw

/-! # The susceptibility coefficient of the cubic-lattice pressure error -/
noncomputable section
open Filter Topology
namespace IsingBounds.Torus

/-- The susceptibility is taken from the derivative of the same thermodynamic
pressure that appears in the approximation error. -/
theorem error_asymptotic (K : ℝ) (hK : 0 ≤ K) {χ : ℝ}
    (hc : Tendsto (fun h => deriv (bulk K) h / h) (𝓝[>] 0) (𝓝 χ)) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * error K n) atTop (𝓝 (χ/4)) := by
  have hm : Tendsto (fun h => fieldMag (moments K) h / h) (𝓝[>] 0) (𝓝 χ) := by
    apply hc.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [mag_eq K hK hh]
  have h := (cubes_cubicFamily K hK).stable.tail_asymptotic hm (zero_series_limit K hK)
  apply h.congr'
  filter_upwards with n
  rw [error, raw, add_comm (3*K), ← sub_sub_eq_add_sub]
  rfl

end IsingBounds.Torus
