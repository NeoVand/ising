import GlueLattice
import LocalCube
import Mathlib.Data.ZMod.Defs

/-! The exact action of the cubic lattice on rectangular screw tori.
Integer division records signed crossings, including backward steps. -/
noncomputable section
namespace FieldParity.Local.Zero
open FieldGlue.Box TilePressure IsingWind.Flat
open scoped Fin.CommRing
variable {t r s L : ℕ} [NeZero t] [NeZero r] [NeZero s]

def wraps (x : Fin t) (u : ℤ) : ℤ := ((x.val:ℤ)+u) / t

theorem carry (x : Fin t) (u : ℤ) :
    (((x + (u:Fin t)).val:ℤ)) + (t:ℤ)*wraps x u = x.val + u := by
  have hx : ((x.val:ℤ) : Fin t) = x := by
    rw [Int.cast_natCast]
    apply Fin.ext
    rw [Fin.val_natCast,Nat.mod_eq_of_lt x.isLt]
  have he : x + (u:Fin t) = ((x.val:ℤ)+u : ℤ) := by rw [Int.cast_add,hx]
  rw [he,Fin.val_intCast,Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne t))]
  exact Int.emod_add_mul_ediv _ _

theorem wraps_zero (x : Fin t) : wraps x 0 = 0 := by
  have h := carry x 0
  simp only [Int.cast_zero,add_zero] at h
  apply mul_left_cancel₀ (by exact_mod_cast NeZero.ne t : (t:ℤ) ≠ 0)
  linarith

theorem wraps_add (x : Fin t) (u v : ℤ) :
    wraps x (u+v) = wraps x u + wraps (x+(u:Fin t)) v := by
  have h := carry x (u+v)
  rw [Int.cast_add,← add_assoc] at h
  apply mul_left_cancel₀ (by exact_mod_cast NeZero.ne t : (t:ℤ) ≠ 0)
  linarith only [h,carry x u,carry (x+(u:Fin t)) v]

theorem wraps_one (x : Fin t) : wraps x 1 = if x+1=0 then 1 else 0 := by
  have h := carry x 1
  rw [Int.cast_one] at h
  have he := plus_one x
  have hz : (0:Fin t).val = 0 := rfl
  apply mul_left_cancel₀ (by exact_mod_cast NeZero.ne t : (t:ℤ) ≠ 0)
  by_cases hx : x.val + 1 < t
  · rw [Nat.mod_eq_of_lt hx] at he
    rw [ite_eq_right (by omega)]
    rw [he] at h
    push_cast at h
    linarith
  · have ht : x.val + 1 = t := by omega
    rw [ht,Nat.mod_self] at he
    rw [ite_eq_left (Fin.ext he)]
    rw [he] at h
    omega

def torusMove (w : Plane r s) (x : Pt t r s) (v : Cubic) : Pt t r s :=
  (x.1 + (v 0 : Fin t), x.2 + ((v 1 : Fin r),(v 2 : Fin s)) - wraps x.1 (v 0) • w)

theorem move_zero (w : Plane r s) (x : Pt t r s) : torusMove w x 0 = x := by
  simp [torusMove,wraps_zero,show ((0:Fin r),(0:Fin s)) = (0:Plane r s) from rfl]

theorem move_add (w : Plane r s) (x : Pt t r s) (u v : Cubic) :
    torusMove w (torusMove w x u) v = torusMove w x (u+v) := by
  simp only [torusMove,Pi.add_apply,Int.cast_add,wraps_add,add_smul]
  refine Prod.ext (add_assoc _ _ _) ?_
  change x.2 + ((u 1 : Fin r),(u 2 : Fin s)) - _ + ((v 1 : Fin r),(v 2 : Fin s)) - _ =
    x.2 + (((u 1 : Fin r),(u 2 : Fin s)) + ((v 1 : Fin r),(v 2 : Fin s))) - _
  abel

theorem move_axis (w : Plane r s) (x : Pt t r s) (j : Fin 3) :
    torusMove w x (axis j) = advance w x j := by
  fin_cases j
  · simp [torusMove,axis,advance,wraps_one]
    split <;> simp
  · simp [torusMove,axis,advance,wraps_zero]
  · simp [torusMove,axis,advance,wraps_zero]

theorem cast_inj (ht : 2*L < t) {u v : ℤ} (hu : -(L:ℤ) ≤ u ∧ u ≤ L)
    (hv : -(L:ℤ) ≤ v ∧ v ≤ L) (he : (u:Fin t) = (v:Fin t)) : u = v := by
  have h := congrArg Fin.val he
  rw [Fin.val_intCast,Fin.val_intCast] at h
  have hm : u % t = v % t := by
    have h1 := Int.emod_nonneg u (by exact_mod_cast NeZero.ne t : (t:ℤ) ≠ 0)
    have h2 := Int.emod_nonneg v (by exact_mod_cast NeZero.ne t : (t:ℤ) ≠ 0)
    omega
  exact Int.eq_of_sub_eq_zero (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (Int.modEq_iff_dvd.mp (show v ≡ u [ZMOD (t:ℤ)] from hm.symm)) (by omega))

theorem move_inj (w : Plane r s) (x : Pt t r s)
    (ht : 2*L < t) (hr : 2*L < r) (hs : 2*L < s) :
    Set.InjOn (torusMove w x) ↑(cube L) := by
  intro u hu v hv he
  have h₁ := Finset.mem_Icc.mp (show u ∈ cube L from hu)
  have h₂ := Finset.mem_Icc.mp (show v ∈ cube L from hv)
  have eq0 : u 0 = v 0 := cast_inj ht ⟨h₁.1 0,h₁.2 0⟩ ⟨h₂.1 0,h₂.2 0⟩
    (add_left_cancel (show x.1 + (u 0 : Fin t) = x.1 + (v 0 : Fin t) from congrArg Prod.fst he))
  have hd := congrArg Prod.snd he
  simp only [torusMove,eq0,sub_left_inj,add_right_inj,Prod.mk.injEq] at hd
  ext i
  fin_cases i
  · exact eq0
  · exact cast_inj hr ⟨h₁.1 1,h₁.2 1⟩ ⟨h₂.1 1,h₂.2 1⟩ hd.1
  · exact cast_inj hs ⟨h₁.1 2,h₁.2 2⟩ ⟨h₂.1 2,h₂.2 2⟩ hd.2

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.move_zero
#print axioms FieldParity.Local.Zero.move_add
#print axioms FieldParity.Local.Zero.move_axis
#print axioms FieldParity.Local.Zero.move_inj
