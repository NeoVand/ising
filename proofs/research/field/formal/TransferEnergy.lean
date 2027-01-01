import TransferCoords
import TransferPlane

open Finset IsingBand
noncomputable section
namespace TransferBridge
variable {m n : ℕ} [NeZero m] [NeZero n]

abbrev Layers (m n : ℕ) := Fin m → Finset (Mom n)

def atom (s : Layers m n) (i : Box m n) : ℝ := Spin.spin (s i.1) i.2

def energy (s : Layers m n) (k h : ℝ) : ℝ :=
  (∑ i, h * atom s i) + ∑ i, ∑ j : Fin 3, k * atom s i * atom s (i + moves m n j)

def inPlane (s : Layers m n) (k h : ℝ) (t : Fin m) :=
  ∑ i : Mom n, (h * Spin.spin (s t) i +
    k * Spin.spin (s t) i * Spin.spin (s t) (i+(1,0)) +
    k * Spin.spin (s t) i * Spin.spin (s t) (i+(0,1)))

def vertical (s : Layers m n) (k : ℝ) (t : Fin m) :=
  k * ∑ i : Mom n, Spin.spin (s t) i * Spin.spin (s (t+1)) i

theorem step_energy (hn : 3 ≤ n) (s : Layers m n) (k h : ℝ) (t : Fin m) :
    Spin.step (Spin.square n) k h (s t) (s (t+1)) =
    Real.exp (inPlane s k h (t+1) + vertical s k t) := by
  rw [Spin.step,plane hn]
  congr 1
  simp only [inPlane,vertical, sum_add_distrib, mul_assoc, ← mul_sum]
  ring

theorem energy_eq (s : Layers m n) (k h : ℝ) :
    energy s k h = (∑ t, inPlane s k h t) + ∑ t, vertical s k t := by
  rw [energy,Fintype.sum_prod_type,Fintype.sum_prod_type,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [vertical, mul_sum,inPlane,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp [atom,Fin.sum_univ_three,moves,show i + (0,0) = i from add_zero i]
  ring

theorem energy_weight (hn : 3 ≤ n) (s : Layers m n) (k h : ℝ) :
    (∏ t, Spin.step (Spin.square n) k h (s t) (s (t+1))) = Real.exp (energy s k h) := by
  simp only [step_energy hn,← Real.exp_sum,sum_add_distrib,energy_eq]
  congr 2
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin m)) (inPlane s k h)

end TransferBridge
#print axioms TransferBridge.energy_weight
