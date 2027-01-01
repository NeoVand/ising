import ZeroPressureGap
import CloseFlatSeven
import RenewFlatUniform
import RenewDirection
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open FieldTower WindingBand IsingBand
variable {κ : ℝ} {n r : ℕ}

/-- No input spectrum, correlations, trial exponent or mass gap. -/
theorem joint_cube (hk : 0 < κ) (hn : 2*(r+2) < n) :
    let L := shellEstimate κ r
    let U := L + shellWidth r
    let E := base κ 0 n - FieldTower.bulk κ 0
    L ≤ axial hk ∧ axial hk ≤ U ∧
    exp (-U*n) / (8*(n:ℝ)^3) ≤ E ∧
    E ≤ 4704*(n:ℝ)^7*exp ((4-(n:ℝ))*L) ∧
    ∃ (_inst : NeZero n) (l : ℝ) (S : Spectrum n), Data κ 0 (physicalGrid n) l S ∧
      ∃ i ∈ S.modes, 0 < S.val i ∧ (∀ j ∈ S.modes, S.val j ≤ S.val i) ∧
        L ≤ -log (S.val i) ∧ -log (S.val i) ≤ U := by
  have h : NeZero n := ⟨by omega⟩
  obtain ⟨l,S,D⟩ := data_exists (by omega : 3 ≤ n) hk 0 (physicalGrid n)
  obtain ⟨hl,hu⟩ := shell_interval hk r
  exact ⟨hl,hu,torus_pressure_floor hk hn,(pressure_flat_shell hk (by omega) r).2,
    h,l,S,D,torus_bracket hk hn D⟩

theorem bulk_window (hk : 0 < κ) (hn : 15 ≤ n) :
    let E := base κ 0 n - FieldTower.bulk κ 0
    exp (-axial hk*n) / (28800 * (n:ℝ)^7) ≤ E ∧
    E ≤ 4704*(n:ℝ)^7 * exp ((4-(n:ℝ))*axial hk) :=
  ⟨pressure_seven hk hn,(pressure_flat7 hk (by omega)).2⟩

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.joint_cube
#print axioms FieldParity.Local.Zero.bulk_window
