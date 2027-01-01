import GlueLattice

/-! The seam mask is forced by an ordinary integer lift along physical
nearest-neighbour edges. Negative heights are allowed. -/
noncomputable section
namespace FieldGlue.Box
open Finset IsingCover
variable {t r s M : ℕ} [NeZero t] [NeZero r] [NeZero s] [NeZero M]

theorem sheet_step (j : Fin t) (z : ℤ) :
    decide (j+1=0) = xor (sheet t (j.val+z*t)) (sheet t (j.val+z*t+1)) := by
  have he := plus_one j
  have hz : (0 : Fin t).val = 0 := rfl
  have ht : (t:ℤ) ≠ 0 := by omega
  have hj : (j.val:ℤ) / t = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  by_cases h : j.val+1<t
  · rw [Nat.mod_eq_of_lt h] at he
    rw [show (j.val:ℤ)+z*t+1=j.val+1+z*t by ring]
    unfold sheet
    rw [Int.add_mul_ediv_right _ _ ht,Int.add_mul_ediv_right _ _ ht,hj,
      Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    simp [show j+1≠0 by omega]
  · rw [show j.val+1=t by omega,Nat.mod_self] at he
    rw [show (j.val:ℤ)+z*t+1=(0+z*t)+t by linarith [show (j.val:ℤ)+1=t by omega],
      sheet_add (NeZero.pos _)]
    unfold sheet
    rw [Int.add_mul_ediv_right _ _ ht,Int.add_mul_ediv_right _ _ ht,hj,Int.zero_ediv]
    simp [show j+1=0 by omega]

variable {w : Plane r s} {κ h : ℝ} {X E : Fin M → Type} {N : Cycle X E}

structure Lift (S : Split (lattice t w κ h) (glue N)) where
  j : Fin M
  H : ∀ i, Piece (X i) → ℤ
  projects : ∀ i u, ∃ z : ℤ, H i u = ((S.inside (point i u)).1.val:ℤ) + z*t
  slope : ∀ i e, H i ((N i).dst e) =
    H i ((N i).src e) + if (S.emb ⟨i,e⟩).2=0 then 1 else 0
  increasing : ∀ i, H i (some none) < H i none
  joints : ∀ i, H i none = H (i+1) (some none) + if i=j then (t:ℤ) else 0

namespace Lift
variable {S : Split (lattice t w κ h) (glue N)} (L : Lift S)

theorem bond (i : Fin M) (e : E i) :
    cut t r s (S.emb ⟨i,e⟩) =
      xor (sheet t (L.H i ((N i).src e))) (sheet t (L.H i ((N i).dst e))) := by
  obtain ⟨z,hz⟩ := L.projects i ((N i).src e)
  have hh : (S.emb ⟨i,e⟩).1 = S.inside (point i ((N i).src e)) := S.srcA ⟨i,e⟩
  rw [L.slope,hz,← hh]
  by_cases h : (S.emb ⟨i,e⟩).2=0
  · simpa [cut,h] using sheet_step (S.emb ⟨i,e⟩).1.1 z
  · simp [cut,h]

def heights : Heights N (cut t r s ∘ S.emb) t :=
  ⟨L.j,L.H,NeZero.pos _,L.increasing,L.joints,L.bond⟩

include L in
theorem winding : Winding N (cut t r s ∘ S.emb) := L.heights.winding

def ring [∀ i, Fintype (X i)] [∀ i, Fintype (E i)] :
    Ring (lattice t w κ h) (cut t r s) t M :=
  ⟨X,E,inferInstance,inferInstance,N,S,L.heights⟩

end Lift
end FieldGlue.Box
#print axioms FieldGlue.Box.sheet_step
#print axioms FieldGlue.Box.Lift.bond
#print axioms FieldGlue.Box.Lift.winding
#print axioms FieldGlue.Box.Lift.ring

