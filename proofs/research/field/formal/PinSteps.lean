import PinInterior
import CubicTorus
open IsingCover IsingCover.Periodic Finset IsingWind.Flat BulkBridge
noncomputable section
namespace HardPin
def basis (j : Fin 3) : Cubic := fun i => if i = j then 1 else 0

theorem basis_ne (j : Fin 3) : basis j ≠ 0 := by
  intro h
  simpa [basis] using congrFun h j

theorem site_injective : Function.Injective atSite := by
  intro x y he
  change (x 0,x 1,x 2) = (y 0,y 1,y 2) at he
  simp only [Prod.mk.injEq] at he
  ext i; fin_cases i <;> exact (by first | exact he.1 | exact he.2.1 | exact he.2.2)

abbrev Dir := Fin 3 ⊕ Fin 3
def move : Dir → Cubic := Sum.elim basis (fun d => -basis d)
def shift (w : Cubic) (j : Dir) := w + move j

theorem steps_sum (f : Spin.Site → ℕ) (w : Cubic) :
    (∑ j : Dir, f (atSite (shift w j))) = ∑ x ∈ Spin.cubic.adj (atSite w), f x := by
  change _ = ∑ x ∈ Spin.steps3.map (Equiv.addLeft (atSite w)).toEmbedding, f x
  rw [sum_map,Fintype.sum_sum_type,Fin.sum_univ_three,Fin.sum_univ_three]
  simp [Spin.steps3,shift,move]
  change f (atSite w + (1,0,0)) + f (atSite w + (0,1,0)) + f (atSite w + (0,0,1)) +
      (f (atSite w + (-1,0,0)) + f (atSite w + (0,-1,0)) + f (atSite w + (0,0,-1))) = _
  ac_rfl

variable (Γ : AddSubgroup Cubic)

theorem neighbors (w : Cubic) (j : Dir) :
    adj (proj Γ ∘ basis) (proj Γ w) j = proj Γ (shift w j) := by
  cases j <;> simp [adj,shift,move,sub_eq_add_neg]

theorem count_heat {r : Cubic ⧸ Γ → Spin.Site} (w : Cubic)
    (hr : ∀ j, r (proj Γ (shift w j)) = atSite (shift w j)) (A : Finset Spin.Site) :
    degree (adj (proj Γ ∘ basis) (proj Γ w)) (readGas r A) =
      #(Spin.cubic.adj (atSite w) ∩ A) := by
  let f : Spin.Site → ℕ := fun x => if x ∈ A then 1 else 0
  suffices hh : degree (adj (proj Γ ∘ basis) (proj Γ w)) (readGas r A) =
      ∑ j : Dir, f (atSite (shift w j)) by
    rw [hh, steps_sum]
    simp [f]

  unfold degree
  refine sum_congr rfl fun j _ => ?_
  rw [neighbors]
  by_cases hx : atSite (shift w j) ∈ A <;> simp [readGas,hr,f,hx]
end HardPin
#print axioms HardPin.steps_sum
#print axioms HardPin.neighbors
#print axioms HardPin.count_heat
