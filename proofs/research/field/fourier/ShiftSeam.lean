import ShiftTrace
import TransferPath
import TransferEnergy

/-! Direct spin sum on a periodic cubic lattice with axial period (t,w). -/
noncomputable section
open Finset Spin IsingBand TransferBridge
namespace WindingBand
variable {n t : ℕ} [NeZero n] [NeZero t]

/-- The predecessor of site i in the bottom layer has coordinate w+i
in the top layer. All other vertical bonds preserve the coordinate. -/
def jump (w : Mom n) (j : Fin t) : Mom n :=
  if j + 1 = 0 then w else 0

def spinEnergy (κ h : ℝ) (w : Mom n) (s : Layers t n) : ℝ :=
  (∑ j, inPlane s κ h j) +
  ∑ j, κ * ∑ i, spin (s j) (jump w j + i) * spin (s (j+1)) i

theorem seam_step (hn : 3 ≤ n) (κ h : ℝ) (w : Mom n) (s : Layers t n) (j : Fin t) :
    Mat n κ h (s j) (move (jump w j) (s (j+1))) =
    Real.exp (inPlane s κ h (j+1) +
      κ * ∑ i, spin (s j) (jump w j+i) * spin (s (j+1)) i) := by
  unfold Mat
  rw [← step_move (-jump w j),move_neg,Spin.step,plane hn]
  have hh (i : Mom n) : spin (move (-jump w j) (s j)) i = spin (s j) (jump w j+i) := by
    simpa using spin_move (-jump w j) (s j) (jump w j+i)
  congr 1
  simp only [inPlane,hh,sum_add_distrib,mul_assoc,←mul_sum]
  ring

omit [NeZero t] in
theorem seam_wrap (w : Mom n) (X : Finset (Mom n)) (s : Layers t n) (j : Fin (t+1)) :
    move (jump w j) (Fin.cons (α:=fun _ => Finset (Mom n)) X s (j+1)) =
      Fin.snoc (α:=fun _ => Finset (Mom n)) s (move w X) j := by
  induction j using Fin.lastCases with
  | last => simp [jump]
  | cast i =>
    have he : i.castSucc + 1 = i.succ := by
      ext
      rw [Fin.val_add_one_of_lt (Fin.castSucc_lt_last i)]
      rfl
    simp [jump,he,move_zero]

theorem seam_sum (κ h : ℝ) (w : Mom n) :
    shiftedZ κ h t w =
      ∑ s : Layers t n, ∏ j, Mat n κ h (s j) (move (jump w j) (s (j+1))) := by
  cases t with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ t =>
    rw [shiftedZ,cons_sum]
    refine sum_congr rfl fun X _ => ?_
    rw [expand_transfer]
    simp only [seam_wrap]

theorem spin_sum (hn : 3 ≤ n) (κ h : ℝ) (w : Mom n) :
    shiftedZ κ h t w = ∑ s : Layers t n, Real.exp (spinEnergy κ h w s) := by
  rw [seam_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [seam_step hn,← Real.exp_sum,sum_add_distrib,spinEnergy]
  congr 2
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin t)) (inPlane s κ h)

theorem shiftedZ_pos (hn : 3 ≤ n) (κ h : ℝ) (w : Mom n) :
    0 < shiftedZ κ h t w := by
  rw [spin_sum hn]
  exact sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

end WindingBand
#print axioms WindingBand.seam_step
#print axioms WindingBand.seam_wrap
#print axioms WindingBand.seam_sum
#print axioms WindingBand.spin_sum
#print axioms WindingBand.shiftedZ_pos
