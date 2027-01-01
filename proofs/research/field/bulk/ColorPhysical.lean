import ColorGap
import ShiftGrid
noncomputable section
open IsingCover IsingCover.Periodic IsingWind IsingWind.Flat TilePressure
open Real Finset Filter Topology
open scoped Classical
namespace FieldColor

open Spin WindingBand IsingBand

/-- On every square cross section of side at least three, the top
transfer eigenvalue has a positive eigenvector and every centered
mode in the complete spectral decomposition obeys this bound.
The exponent is uniform in both coupling and section size. -/
theorem physical_gap {k h : ℝ} (hk : 0 < k) (hh : h ≠ 0)
    {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ∃ l S, Data k h (physicalGrid n) l S ∧
      (∀ i ∈ S.modes, S.val i ≤ exp (-2*|h|)) ∧
      (∀ t : ℕ, 0 < t → log (1+S.trace t) ≤
        4*t*n^2*exp (-2*|h|)^t/(1-exp (-2*|h|))) := by
  obtain ⟨l,S,hD,he⟩ := finite_gap hk hh hn (physicalGrid n)
  refine ⟨l,S,hD,he,fun t ht => ?_⟩
  exact ((log_trace hk.le hh hn hD ht).trans_eq (by ring))

end FieldColor
#print axioms FieldColor.physical_gap
