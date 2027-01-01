import ZeroPressureGain
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open WindingBand IsingBand FieldGlue.Box
variable {κ h h' r l l' : ℝ} {n : ℕ} [NeZero n] {e e' : Grid n} {S T : Spectrum n}

open Spin
/-- Every ceiling for the entire excited spectrum at the smaller field improves
by twice the *physical cylindrical pressure gain* in logarithmic units. -/
theorem pressure_gap (hk : 0 ≤ κ) (hh : 0 ≤ h) (hu : h ≤ h') (hn : 3 ≤ n)
    (D : Data κ h e l S) (F : Data κ h' e' l' T)
    (hr : 0 ≤ r) (hs : ∀ i ∈ S.modes, S.val i ≤ r) (j : T.Mode) (hj : j ∈ T.modes) :
    T.val j ≤ exp (-2 * (cylinderPressure n l' - cylinderPressure n l)) * r := by
  rw [show -2 * (cylinderPressure n l' - cylinderPressure n l) =
      (↑(2:ℕ):ℝ) * perronCost n l l' by unfold perronCost; push_cast; ring,exp_nat_mul]
  refine gap_convert D F (pow_pos (exp_pos _) _)
    (by positivity : 0 ≤ (n:ℝ)*n * exp (countCost n)^2) ?_ hr hs j hj
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  have : NeZero t := ⟨by omega⟩
  exact seam_increment hk hh hu hn D F

/-- Hamiltonian statement. Both physical spectral decompositions are constructed. -/
theorem pressure_gap_physical (hk : 0 < κ) (hh : 0 ≤ h) (hu : h ≤ h') (hn : 3 ≤ n) :
    ∃ l S l' T, Data κ h (physicalGrid n) l S ∧ Data κ h' (physicalGrid n) l' T ∧
      log (cosh h'/cosh h) ≤ cylinderPressure n l' - cylinderPressure n l ∧
      ∀ r : ℝ, 0 ≤ r → (∀ i ∈ S.modes, S.val i ≤ r) →
        ∀ j ∈ T.modes, T.val j ≤ exp (-2 * (cylinderPressure n l' - cylinderPressure n l)) * r := by
  obtain ⟨p,A,H⟩ := data_exists hn hk h (physicalGrid n)
  obtain ⟨q,B,J⟩ := data_exists hn hk h' (physicalGrid n)
  exact ⟨p,A,q,B,H,J,cylinder_gain hk.le hh hu hn H J,fun _ => pressure_gap hk.le hh hu hn H J⟩

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.pressure_gap
#print axioms FieldParity.Local.Zero.pressure_gap_physical
