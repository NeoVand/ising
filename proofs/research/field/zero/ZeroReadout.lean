import ZeroMain
import RenewDirectionPressure
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open WindingBand IsingBand FieldGlue.Box
variable {κ h h' r l l' : ℝ} {n : ℕ} [NeZero n] {e e' : Grid n} {S T : Spectrum n}

open Spin FieldTower

theorem finite_section (D : Data κ h e l S) :
    0 ≤ base κ h n - cylinderPressure n l ∧
    base κ h n - cylinderPressure n l ≤ log 2 / n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hx := log_le_log (by linarith [S.trace_nonneg n] : 0 < 1+S.trace n)
    (D.trace_size n)
  have hu : Fintype.card (Finset (Mom n)) = 2^(n*n) := by simp [Mom]
  rw [hu,Nat.cast_pow,log_pow,←D.pressure] at hx
  push_cast at hx
  simp only [FieldTower.base,TransferBridge.base,NeZero.ne n,↓reduceDIte]
  constructor
  · apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (n:ℝ)^3)
    rw [D.pressure]
    exact log_nonneg (by linarith [S.trace_nonneg n])
  rw [le_div_iff₀ hp]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (n:ℝ)^2)).mp
  linarith only [hx]

def readout (κ h : ℝ) (r n : ℕ) :=
  shellEstimate κ r + 2 * (base κ h n - base κ 0 n - 3*log 2/n)

theorem readout_transfer (hk : 0 < κ) (hh : 0 ≤ h) {a : ℕ} (hn : 2*(a+2) < n)
    (D : Data κ h e l S) (j : S.Mode) (hj : j ∈ S.modes) :
    S.val j ≤ exp (-readout κ h a n) := by
  obtain ⟨p,A,H⟩ := data_exists (by omega : 3 ≤ n) hk 0 (physicalGrid n)
  apply (pressure_gap hk.le le_rfl hh (by omega) H D (exp_pos _).le
    (from_shell hk hn H) j hj).trans
  rw [←exp_add,exp_le_exp,readout]
  have hz : 0 ≤ log 2/(n:ℝ) := div_nonneg (log_nonneg (by norm_num)) (by positivity)
  rw [mul_div_assoc]
  linarith only [(finite_section H).1,(finite_section D).2,hz]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.finite_section
#print axioms FieldParity.Local.Zero.readout_transfer
