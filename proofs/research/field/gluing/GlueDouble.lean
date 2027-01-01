import GlueLattice
/-! The two-sheet graph is the genuine shifted graph at twice the
height and twice the shift, by an explicit translation of the second
sheet. This applies with unequal horizontal lengths. -/
noncomputable section
namespace FieldGlue.Box
open Finset IsingCover
variable {t r s : ℕ} [NeZero t] [NeZero r] [NeZero s]

def L (p : Pt t r s) : Pt (t+t) r s := (p.1.castAdd t,p.2)
def R (w : Plane r s) (p : Pt t r s) : Pt (t+t) r s := (Fin.natAdd t p.1,p.2+w)

def doubling (t : ℕ) (w : Plane r s) :
    Pt t r s ⊕ Pt t r s ≃ Pt (t+t) r s :=
  (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.refl _).prodCongr (Equiv.addRight w))).trans
    ((Equiv.sumProdDistrib _ _ _).symm.trans (finSumFinEquiv.prodCongr (Equiv.refl _)))

omit [NeZero r] [NeZero s] in
theorem nextL (j : Fin t) : j.castAdd t + 1 =
    if j+1=0 then Fin.natAdd t (j+1) else (j+1).castAdd t := by
  have hz : (0 : Fin t).val = 0 := rfl
  have he := plus_one j
  apply Fin.ext
  rw [plus_one,Fin.val_castAdd,Nat.mod_eq_of_lt (by omega)]
  by_cases h : j.val + 1 < t
  · rw [Nat.mod_eq_of_lt h] at he
    rw [ite_eq_right (by omega : j+1≠0),Fin.val_castAdd,he]
  · rw [show j.val+1=t by omega,Nat.mod_self] at he
    rw [ite_eq_left (by omega : j+1=0),Fin.val_natAdd,he]
    omega

omit [NeZero r] [NeZero s] in
theorem nextR (j : Fin t) : Fin.natAdd t j + 1 =
    if j+1=0 then (j+1).castAdd t else Fin.natAdd t (j+1) := by
  have hz : (0 : Fin t).val = 0 := rfl
  have he := plus_one j
  apply Fin.ext
  rw [plus_one,Fin.val_natAdd]
  by_cases h : j.val + 1 < t
  · rw [Nat.mod_eq_of_lt h] at he
    rw [ite_eq_right (by omega : j+1≠0),Fin.val_natAdd,Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show j.val+1=t by omega,Nat.mod_self] at he
    rw [ite_eq_left (by omega : j+1=0),Fin.val_castAdd,he,
      show t+j.val+1=t+t by omega,Nat.mod_self]

theorem advanceL (w : Plane r s) (p : Pt t r s) (i : Fin 3) :
    advance (w+w) (L p) i =
    if cut t r s (p,i) then R w (advance w p i) else L (advance w p i) := by
  rcases p with ⟨j,u⟩
  fin_cases i
  · have hne : j.castAdd t + 1 ≠ 0 := by
      intro h
      have h' := congrArg Fin.val h
      rw [plus_one,Fin.val_castAdd,Nat.mod_eq_of_lt (by omega),Fin.val_zero] at h'
      omega
    by_cases h : j+1 = 0 <;>
      simp [advance,L,R,cut,hne] <;> simp [nextL,h]
  · rfl
  · rfl

theorem advanceR (w : Plane r s) (p : Pt t r s) (i : Fin 3) :
    advance (w+w) (R w p) i =
    if cut t r s (p,i) then L (advance w p i) else R w (advance w p i) := by
  rcases p with ⟨j,u⟩
  fin_cases i
  · have hne : Fin.natAdd t (j+1) ≠ 0 := by
      intro h
      have h' := congrArg Fin.val h
      rw [Fin.val_natAdd,Fin.val_zero] at h'
      exact (Nat.ne_of_gt (Nat.add_pos_left (NeZero.pos t) _)) h'
    change (Fin.natAdd t j + 1, if Fin.natAdd t j+1 = 0 then u+w-(w+w) else u+w) = _
    rw [nextR]
    by_cases h : j+1 = 0
    · have hz : Fin.castAdd t (0 : Fin t) = 0 := rfl
      simp [advance,L,cut,h,hz]
    · rw [ite_eq_right h,ite_eq_right hne]
      simp [advance,R,cut,h]
  · simp [advance,R,cut,add_right_comm]
  · simp [advance,R,cut,add_right_comm]

end FieldGlue.Box
#print axioms FieldGlue.Box.nextL
#print axioms FieldGlue.Box.nextR
#print axioms FieldGlue.Box.advanceL
#print axioms FieldGlue.Box.advanceR

