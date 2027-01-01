import ZeroReadout
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open WindingBand IsingBand FieldTower TilePressure
variable {κ a b h : ℝ} {r n : ℕ}

theorem common_lower (hk : 0 < κ) (hh : 0 ≤ h) (hn : 2*(r+2) < n) :
    readout κ h r n ≤ lengthRate hk hh (axis 0) ∧
    ∃ (_inst : NeZero n) (l : ℝ) (S : Spectrum n), Data κ h (physicalGrid n) l S ∧
      ∀ i ∈ S.modes, S.val i ≤ exp (-readout κ h r n) := by
  have hi : NeZero n := ⟨by omega⟩
  obtain ⟨l,S,D⟩ := data_exists (by omega : 3 ≤ n) hk h (physicalGrid n)
  refine ⟨?_,hi,l,S,D,readout_transfer hk hh hn D⟩
  apply le_trans _ (pressure_increment hk le_rfl hh (axis 0))
  have ht : (taxicab (axis 0)).toNat = 1 := by norm_num [taxicab,axis]
  rw [ht,Nat.cast_one,one_mul,readout]
  exact add_le_add (shell_interval hk r).1 (mul_le_mul_of_nonneg_left
    (pressure_gain_lower hk le_rfl hh (by omega)) (by norm_num))

/-- All fields and couplings. No input of transitivity, mixing or a bulk limit. -/
theorem field_response (hk : 0 < κ) (ha : 0 ≤ a) (hab : a ≤ b) :
    let d := FieldTower.bulk κ b - FieldTower.bulk κ a
    log (cosh b / cosh a) ≤ d ∧
    (∀ x : Cubic, x ≠ 0 → C b (cubicK κ) x 0 ≤
      exp (-2 * ((taxicab x).toNat + 1 : ℝ) * d) * C a (cubicK κ) x 0) ∧
    ∀ x : Cubic, lengthRate hk ha x + ((taxicab x).toNat:ℝ) * 2 * d ≤
      lengthRate hk (ha.trans hab) x := by
  refine ⟨pressure_cosh hk.le ha hab,?_,pressure_increment hk ha hab⟩
  intro x hx
  apply (pressure_covariance hk ha hab hx).trans_eq
  rw [←exp_nat_mul]
  push_cast
  ring_nf

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.common_lower
#print axioms FieldParity.Local.Zero.field_response
