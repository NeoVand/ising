import SpinTrace
open Finset IsingBand Spin
noncomputable section
namespace TransferBridge
variable {n : ℕ} [NeZero n]

theorem four (hn : 3 ≤ n) (i : Mom n) (f : Mom n → ℝ) :
    (∑ j ∈ (square n).adj i, f j) =
      f (i+(1,0)) + f (i-(1,0)) + f (i+(0,1)) + f (i-(0,1)) := by
  have hv : (1 : Fin n).val = 1 := by
    change ((1:ℕ) % n) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have ho : (1:Fin n) ≠ 0 := by intro h; rw [h, Fin.val_zero] at hv; omega
  have ht : (1:Fin n) ≠ -1 := by
    intro h
    have he := congrArg Fin.val h
    rw [Fin.val_neg, ite_eq_right ho, hv] at he
    omega
  let a := ((1,0) : Mom n)
  let b := ((0,1) : Mom n)
  have no : i ∉ ({i+a, i-a, i+b, i-b} : Finset (Mom n)) := by
    simp [sub_eq_add_neg, a, b, ho]
  have h₁ : i+a ∉ ({i-a,i+b,i-b} : Finset (Mom n)) := by
    simp [sub_eq_add_neg, a, b, ho, ht]
  have h₂ : i-a ∉ ({i+b,i-b} : Finset (Mom n)) := by
    simp [sub_eq_add_neg, a, b, ho]
  have h₃ : i+b ∉ ({i-b} : Finset (Mom n)) := by
    simp [sub_eq_add_neg, b, ht]
  change (∑ j ∈ ({i+a,i-a,i+b,i-b} : Finset (Mom n)).erase i, f j) = _
  rw [erase_eq_of_notMem no, sum_insert h₁, sum_insert h₂, sum_insert h₃, sum_singleton]
  simp only [a,b,add_assoc]

theorem reverse (f : Mom n → ℝ) (a : Mom n) :
    (∑ i, f i * f (i-a)) = ∑ i, f i * f (i+a) := by
  rw [← Equiv.sum_comp (Equiv.addRight a) (fun i => f i * f (i-a))]
  refine sum_congr rfl fun i _ => ?_
  change f (i+a)*f (i+a-a) = _
  rw [show i+a-a=i by abel,mul_comm]

theorem plane (hn : 3 ≤ n) (f : Mom n → ℝ) :
    (∑ i, ∑ j ∈ (square n).adj i, f i * f j)/2 =
      (∑ i, f i * f (i+(1,0))) + ∑ i, f i * f (i+(0,1)) := by
  simp only [four hn,sum_add_distrib,reverse]
  ring

end TransferBridge
#print axioms TransferBridge.plane
