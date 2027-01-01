import StrictBlocks

/-! Identify the first periodic drop with the axial spin mass without
a bulk pole assumption. -/
open IsingWind IsingWind.Flat IsingTower IsingCover.Periodic IsingCost
open ShapeSymmetry BulkBridge PeriodChain Filter Spin IsingShort IsingBand Real
open scoped Classical Topology
noncomputable section
namespace DiagonalStrict

def firstBit : Character (⊤ : AddSubgroup Cubic) where
  bit x := decide (x 0 % 2 = 1)
  sub := by
    intro x _ y _
    rw [Pi.sub_apply]
    by_cases hx : x 0 % 2 = 1 <;> by_cases hy : y 0 % 2 = 1 <;>
      simp [hx,hy] <;> omega
  nonzero := ⟨e₁,by trivial,by decide⟩

theorem first_kernel : firstBit.kernel = TransferBridge.rect 2 1 := by
  ext w
  rw [TransferBridge.rect_period]
  change (w ∈ (⊤ : AddSubgroup Cubic) ∧ decide (w 0 % 2 = 1) = false) ↔ _
  simp

variable {k h p : ℝ} (hp : Regime p (bond k) (activity k h))
include hp

theorem axial_refinement
    [∀ n, Fintype (Cubic ⧸ family (⊤ : AddSubgroup Cubic) n)]
    [∀ n, DecidableEq (Cubic ⧸ family (⊤ : AddSubgroup Cubic) n)]
    (hh : 0 ≤ h) :
    Refinement (physical hp).bulk TilePressure.axis (fun _ => k) h
      ⊤ (TransferBridge.rect 2 1) e₁ := by
  let c := push hp firstBit
  have hc (x : Cubic) : c.bit ((embedding hp ⊤).φ x) = firstBit.bit x := by
    change firstBit.bit (Function.invFun (point hp) (point hp x)) = _
    rw [Function.leftInverse_invFun (point_inj hp)]
  refine .mk (embedding hp ⊤) (cell hp ⊤) c (physical_metric hp ⊤)
    (HardPin.local_spin hp ⊤ hh c) (by trivial) ?_ ?_ ?_
  · rw [hc]; decide
  · intro x _ hx
    apply cube_min hp
    intro he
    rw [he,map_zero,Character.zero] at hx
    contradiction
  · exact (next_push hp firstBit).trans first_kernel

theorem axial_drop (hh : 0 ≤ h) :
    Rate (fun n => TransferBridge.base k h n - TransferBridge.first k h n)
      ((physical hp).ξ e₁) := by
  let : ∀ n, Fintype (Cubic ⧸ family (⊤ : AddSubgroup Cubic) n) := vertices ⊤
  let : ∀ n, Fintype (Cubic ⧸ family (TransferBridge.rect 2 1) n) :=
    vertices (TransferBridge.rect 2 1)
  have hs := (axial_refinement hp hh).toStage.drop
  have he : ∀ᶠ n in atTop, TransferBridge.base k h n - TransferBridge.first k h n =
      pressure (family ⊤ n) TilePressure.axis (fun _ => k) h -
      pressure (family (TransferBridge.rect 2 1) n) TilePressure.axis (fun _ => k) h := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    let _ : NeZero n := ⟨by omega⟩
    simp only [TransferBridge.base,TransferBridge.first,NeZero.ne n,↓reduceDIte]
    exact congrArg₂ (· - ·) (TransferBridge.cube k h hn).symm (TransferBridge.long k h hn).symm
  constructor
  · intro a ha
    filter_upwards [he,hs.1 a ha] with n hn hx
    exact hn.trans_le hx
  intro b hb
  filter_upwards [he,hs.2 b hb] with n hn hx
  exact hx.trans_eq hn.symm

end DiagonalStrict
#print axioms DiagonalStrict.first_kernel
#print axioms DiagonalStrict.axial_refinement
#print axioms DiagonalStrict.axial_drop
