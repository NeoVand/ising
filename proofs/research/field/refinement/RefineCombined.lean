import RefineCoupled
/-! Combine the standard and coupled lower bounds without selecting
a preferred regime. -/
noncomputable section
open Real Finset FieldBand IsingBand Spin MomentInterval
namespace WindingBand
variable {n : ℕ} [NeZero n] {κ h lam : ℝ} {S : Spectrum n}

def combined (z : Traces n) (q : Mom n) :=
  max (bLow z (ell z) q) (coupled z q)

def combinedCeil (z : Traces n) :=
  (log (hi (z 0 (4*n))) - 2 * ∑ q, combined z q)/(n:ℝ)^3

theorem combined_le (z : Traces n) : combinedCeil z ≤ sharpCeil z :=
  div_le_div_of_nonneg_right (sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => le_max_left _ _) (by norm_num)))
    (by positivity)

theorem Data.combined_bounds (H : Data κ h (physicalGrid n) lam S) :
    let z := measured (n:=n) κ h
    let p := cylinderPressure n lam - 2*S.band n/(n:ℝ)^3
    (∀ q, combined z q ≤ S.rho q^n) ∧
    sharpFloor z ≤ p ∧ p ≤ combinedCeil z ∧ combinedCeil z ≤ sharpCeil z := by
  have R := H.refined
  have hb (q : Mom n) : combined (measured κ h) q ≤ S.rho q^n := by
    apply max_le (R.sharp.2.2.1 q).1
    rw [H.measured_eq]
    exact coupled_sector _ H.pos H.le_one q
  refine ⟨hb,R.sharp.2.2.2.1,?_,combined_le _⟩
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have he : cylinderPressure n lam - 2*S.band n/(n:ℝ)^3 =
      (log (lam^n) - 2*S.band n)/(n:ℝ)^3 := by
    rw [cylinderPressure,log_pow]
    field_simp
  have hh : lam^n ≤ hi (measured (n:=n) κ h 0 (4*n)) := by
    rw [H.measured_eq]
    exact (tightened S H.pos H.le_one).2.2.2.1
  rw [he]
  exact div_le_div_of_nonneg_right (sub_le_sub (log_le_log (pow_pos H.pos _) hh)
    (mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => hb q) (by norm_num))) (by positivity)

end WindingBand
#print axioms WindingBand.combined_le
#print axioms WindingBand.Data.combined_bounds

