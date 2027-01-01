import ZeroResults
import ZeroSeam
import GlueStack
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open FieldGlue.Box WindingBand IsingBand
variable {κ h c : ℝ} {r n t : ℕ} [NeZero n] [NeZero t]

theorem Certificate.shifted (C : Certificate κ c r) (hk : 0 ≤ κ) (hh : 0 ≤ h)
    (hn : 2*(r+2) < n) (ht : 2*(r+2) < t) (w : Mom n) :
    0 ≤ WindingBand.deficit κ h t w ∧
    WindingBand.deficit κ h t w ≤ (n:ℝ)^2 * exp (1 - c*t) := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hu := seam _ (fun _ => hk) (fun _ => hh)
    (FieldGlue.Box.small w κ h) (C.periodic_control hk hh ht hn hn w)
  rw [square_deficit (by omega),FieldGlue.Box.card] at hu
  refine ⟨hu.1,(mul_le_mul_iff_right₀ ht').mp (hu.2.trans_eq ?_)⟩
  push_cast
  ring

omit [NeZero t] in
theorem Certificate.trace (C : Certificate κ c r) (hk : 0 ≤ κ) (hh : 0 ≤ h)
    (hn : 2*(r+2) < n) (ht : 2*(r+2) < t)
    {e : Grid n} {l : ℝ} {S : IsingBand.Spectrum n} (D : Data κ h e l S)
    (hu : (n:ℝ)^2 * exp (1 - c*t) ≤ 1/4) :
    S.trace t ≤ 2 * ((n:ℝ)^2 * exp (1 - c*t)) := by
  have : NeZero t := ⟨by omega⟩
  have hz := (C.shifted hk hh hn ht (0 : Mom n)).2
  rw [D.at_zero] at hz
  exact small_trace (S.trace_nonneg _) (D.trace_doubling _) hu hz

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.Certificate.shifted
#print axioms FieldParity.Local.Zero.Certificate.trace
