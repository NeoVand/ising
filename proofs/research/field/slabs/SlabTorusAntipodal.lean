import SlabTorusCycle
import CloseCovOptimal

/-! No assumption that the spin expectation vanishes. -/
noncomputable section
namespace FieldParity.Local.Zero.Biased
open Finset IsingBand Real WindingBand IsingCover FieldGlue.Box
open scoped Classical Fin.CommRing
variable {n : ℕ} [NeZero n]

theorem antipodal (κ h : ℝ) (hn : 3 ≤ n) (t : ℕ) [NeZero t] :
    ((lattice (t+t) (0:Mom n) κ h).covariance (antipode_site n t) 0)^2 ≤
      2 * WindingBand.deficit κ h (t+t) (0:Mom n) := by
  let A := transfer n κ h ^ t
  have he : Matrix.trace (A*A) = (lattice (t+t) (0:Mom n) κ h).Z := by
    rw [shift_Z hn,←transfer_trace,pow_add]
  have h4 : Matrix.trace ((A*A)*(A*A)) = shiftedZ κ h (2*(t+t)) (0:Mom n) := by
    rw [←transfer_trace,two_mul,pow_add,pow_add]
  have hs (x : Finset (Mom n)) : (sectionSpin x)^2 = 1 := by
    unfold sectionSpin Spin.spin Spin.down
    split <;> norm_num
  have hp : 0 < Matrix.trace (A*A) := he.symm ▸ Graph.Z_pos _
  have hb := minor_covariance_optimal A (transfer_power κ h t) sectionSpin hs hp
  rw [h4] at hb
  have hz := he.trans (shift_Z hn κ h (0:Mom n))
  rw [signed_cov,avg,avg,avg,signed_pair hn,signed_first hn,signed_last hn,←he,
    WindingBand.deficit,zero_add,←hz]
  exact hb

end FieldParity.Local.Zero.Biased
#print axioms FieldParity.Local.Zero.Biased.antipodal

