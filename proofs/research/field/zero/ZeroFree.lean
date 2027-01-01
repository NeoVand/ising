import ZeroDecode
import ZeroLeak
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open TilePressure
variable {κ : ℝ} {r : ℕ}

def free (κ : ℝ) (Λ : Finset Cubic) : World (boxNet 0 (cubicK κ) Λ) κ where
  go x y u := y.val = x.val + u
  zero x := (add_zero _).symm
  rev := by
    intro x y u h
    rw [h,add_neg_cancel_right]
  add := by
    intro x y z u v h₁ h₂
    rw [h₂,h₁,add_assoc]
  unique h h' := Subtype.ext (h.trans h'.symm)
  live := by
    intro i hi
    change cubicK κ i.1.val i.2.val ≠ 0 at hi
    change cubicK κ i.1.val i.2.val = κ ∧ _
    unfold cubicK at hi ⊢
    split at hi
    · rename_i h
      exact ⟨ite_eq_left h,h⟩
    contradiction
  edges := by
    intro x y j hk hj
    refine ⟨(x,y),⟨?_,rfl,rfl⟩,fun i hi => Prod.ext hi.2.1 hi.2.2⟩
    change cubicK κ x.val y.val ≠ 0
    rw [cubicK,ite_eq_left (show ∃ j, y.val = x.val + axis j from ⟨j,hj⟩)]
    exact hk

theorem free_clear (Λ : Finset Cubic) (R : ℕ) : (free κ Λ).clear R := by
  intro x y u v _ _ hu hv
  exact add_left_cancel (hu.symm.trans hv)

theorem free_contract (hk : 0 ≤ κ) (hf : passes κ r) (Λ : Finset Cubic) :
    contraction (boxNet 0 (cubicK κ) Λ) (free κ Λ).balls (r+1) :=
  shell_contract hk (fun _ => rfl) (fun i => cubic_pos hk i.1.val i.2.val)
    (free κ Λ).growth ((free κ Λ).decode (free_clear Λ _)) hf

theorem finite_row (hk : 0 ≤ κ) (hf : passes κ r) {Λ : Finset Cubic} (h0 : (0:Cubic) ∈ Λ) :
    ∑ y ∈ Λ, momentAt 0 (cubicK κ) (pair y 0) Λ ≤ budget (r+1) := by
  rw [←sum_attach]
  apply le_trans _ (global_row _ (fun i => cubic_pos hk i.1.val i.2.val) (fun _ => le_rfl)
    (free κ Λ).growth (free_contract hk hf Λ) ⟨0,h0⟩)
  apply le_of_eq
  apply sum_congr (by ext; simp)
  intro y _
  rw [Suscept.pair_read h0 y]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.free_clear
#print axioms FieldParity.Local.Zero.free_contract
#print axioms FieldParity.Local.Zero.finite_row
