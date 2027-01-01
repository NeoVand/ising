import ZeroWorld
import ZeroChart
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open TilePressure
namespace World
variable {G : Graph V E} {κ : ℝ} (P : World G κ) [Fintype V]

def code (r : ℕ) (x : V) : P.balls (r+1) x ↪ Cubic where
  toFun v := (P.inside.mp v.property).choose
  inj' := by
    intro u v huv
    have h := (P.inside.mp u.property).choose_spec.2
    change (P.inside.mp u.property).choose = (P.inside.mp v.property).choose at huv
    rw [huv] at h
    exact Subtype.ext (P.unique h (P.inside.mp v.property).choose_spec.2)

variable {r : ℕ}

omit [DecidableEq V] in
theorem read (x : V) (u : P.balls (r+1) x) :
    P.code r x u ∈ cube (r+1) ∧ P.go x u.val (P.code r x u) :=
  (P.inside.mp u.property).choose_spec

omit [DecidableEq V] in
theorem decode (hc : P.clear (r+2)) (x : V) :
    Nonempty (Chart G κ P.balls r x) := by
  let f := P.code r x
  refine ⟨f,fun v => (P.read x v).1,?_,?_,⟨?_,?_⟩⟩
  · intro v hv
    apply hc (sub (Nat.le_succ _) (P.read x v).1) (origin _) (P.read x v).2
    rw [hv]
    exact P.zero _
  · intro v hv
    exact mem_sdiff.mpr ⟨(P.read x v).1,fun h =>
      hv (P.inside.mpr ⟨_,h,(P.read x v).2⟩)⟩
  · intro u v i hi ha hb
    obtain ⟨he,j,hj⟩ := P.live _ hi
    rw [ha,hb] at hj
    have h : f v = f u + axis j := hc (sub (Nat.le_succ _) (P.read x v).1)
      (plus (r:=r+1) (s:=1) (P.read x u).1 (unit j)) (P.read x v).2 (P.add (P.read x u).2 hj)
    rw [he,cubicK,ite_eq_left (show ∃ j, f v = f u + axis j from ⟨j,h⟩)]
  · intro u v h
    unfold cubicK at h
    split at h
    · rename_i ha
      obtain ⟨j,hj⟩ := ha
      have ht := P.add (P.rev (P.read x u).2) (P.read x v).2
      change P.go u.val v.val (-f u + f v) at ht
      rw [hj,←add_assoc,neg_add_cancel,zero_add] at ht
      exact P.edges _ _ _ h ht
    contradiction

end World

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.World.read
#print axioms FieldParity.Local.Zero.World.decode
