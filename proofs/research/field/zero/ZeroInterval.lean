import ZeroHeadline
import SlabTorusFloor
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open FieldTower FieldGlue.Box WindingBand IsingBand IsingTower
open TilePressure (axis)
variable {κ h a b d : ℝ} {n : ℕ}

/-- One interval for the physical axial bulk rate and the physical transfer
gap at nonnegative field. Every endpoint is a finite spin calculation. -/
theorem common_interval (hk : 0 < κ) (hh : 0 ≤ h) {r j s : ℕ}
    (hr : 2*(r+2) < n) (hj : 0 < j) (hs : j < s)
    (hn : 2*(2*s+1) < n) (hq : 0 < freeTrial κ h j s) :
    let L := readout κ h r n
    let U := -log (freeTrial κ h j s) / j
    L ≤ lengthRate hk hh (axis 0) ∧ lengthRate hk hh (axis 0) ≤ U ∧
    ∃ (_inst : NeZero n) (l : ℝ) (S : Spectrum n), Data κ h (physicalGrid n) l S ∧
      ∃ i ∈ S.modes, 0 < S.val i ∧ (∀ k ∈ S.modes, S.val k ≤ S.val i) ∧
        L ≤ -log (S.val i) ∧ -log (S.val i) ≤ U := by
  obtain ⟨hb,H,l,S,D,hg⟩ := common_lower hk hh hr
  obtain ⟨i,hi,hi',hm,_,hu⟩ := finite_section_gap hk.le hh hj hs hn hq D
  refine ⟨hb,?_,H,l,S,D,i,hi,hi',hm,?_,hu⟩
  · have hl := (sub_nonneg.mp (trial_error hk.le hh hs).1).trans
      (upper_from_rate hk hh _)
    rw [rate_scale hk hh] at hl
    have ht := log_le_log hq hl
    rw [log_exp] at ht
    rw [le_div_iff₀ (by exact_mod_cast hj : (0:ℝ) < j)]
    linarith only [ht]
  have hl := log_le_log hi' (hg i hi)
  rw [log_exp] at hl
  linarith only [hl]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.common_interval
