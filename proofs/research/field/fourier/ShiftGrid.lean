import ShiftEnergy
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! The two-dimensional periodic Fourier grid with the usual dot product. -/
noncomputable section
open IsingBand
namespace WindingBand
variable {n : ℕ} [NeZero n]

def dot (q w : Mom n) : ZMod n := ZMod.finEquiv n (q.1*w.1 + q.2*w.2)

/-- Negative character on a *translated layer*, so that the shifted
partition function uses a positive sign for the end-to-end shift. -/
def waves (q : Mom n) : AddChar (Mom n) ℂ where
  toFun w := ZMod.stdAddChar (-dot q w)
  map_zero_eq_one' := by simp [dot]
  map_add_eq_mul' u v := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    simp only [dot,Prod.fst_add,Prod.snd_add,map_add,map_mul]
    ring

theorem waves_injective : Function.Injective (waves (n:=n)) := by
  intro p q h
  have he (w : Mom n) : dot p w = dot q w := by
    apply neg_injective
    apply ZMod.injective_stdAddChar
    exact congrArg (fun f : AddChar (Mom n) ℂ => f w) h
  exact Prod.ext (by simpa [dot] using he (1,0)) (by simpa [dot] using he (0,1))

def physicalGrid : Grids := fun _ _ => Equiv.ofBijective waves
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨waves_injective,AddChar.card_eq.symm⟩)

theorem physicalGrid_shift (q w : Mom n) :
    physicalGrid n q (-w) = ZMod.stdAddChar (dot q w) := by
  change ZMod.stdAddChar (-dot q (-w)) = _
  congr 1
  simp [dot,add_comm]

theorem phase (q w : Mom n) (k : ℤ) (hk : (k : ZMod n) = dot q w) :
    physicalGrid n q (-w) = Complex.exp (2 * Real.pi * Complex.I * k / n) := by
  rw [physicalGrid_shift,←hk,ZMod.stdAddChar_coe]

end WindingBand
#print axioms WindingBand.waves_injective
#print axioms WindingBand.physicalGrid_shift
#print axioms WindingBand.phase
