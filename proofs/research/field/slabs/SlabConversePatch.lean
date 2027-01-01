import SlabConverse

/-! A free cube embeds as an induced patch in any sufficiently wide displaced torus. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open FieldGlue.Box FieldGlue.Close
open scoped Classical
variable {κ : ℝ} {t a b R : ℕ} [NeZero t] [NeZero a] [NeZero b]

theorem periodic_dominates (hk : 0 ≤ κ) (ht : 2*(R+1) < t)
    (ha : 2*(R+1) < a) (hb : 2*(R+1) < b) (w : Plane a b) (o : Pt t a b)
    {x : Cubic} (hx : x ∈ cube R) :
    momentAt 0 (cubicK κ) (pair x 0) (cube R) ≤
      avg (lattice t w κ 0) (pair o (torusMove w o x)) := by
  let G := lattice t w κ 0
  let P := periodic κ w (show 2 < t by omega) (show 2 < a by omega) (show 2 < b by omega)
  have hc : P.clear (R+1) := periodic_clear κ w ht ha hb (by omega) (by omega) (by omega)
  let e : cube R ↪ Pt t a b :=
    ⟨fun v => torusMove w o v.val,fun u v he => Subtype.ext
      (move_inj w o (by omega : 2*R < t) (by omega) (by omega) u.property v.property he)⟩
  have hg (u : cube R) : P.go o (e u) u.val := rfl
  have hi : Patch G e (boxK (cubicK κ) (cube R)) := by
    constructor
    · intro u v i hi h₁ h₂
      obtain ⟨he,j,hj⟩ := P.live i hi
      rw [h₁,h₂] at hj
      have hs : v.val = u.val + axis j := hc (World.sub (Nat.le_succ _) v.property)
        (World.plus u.property (World.unit _)) (hg v) (P.add (hg u) hj)
      change (lattice t w κ 0).K i = cubicK κ u.val v.val
      rw [he,cubicK,ite_eq_left (show ∃ j, v.val = u.val + axis j from ⟨j,hs⟩)]
    intro u v hu
    change cubicK κ u.val v.val ≠ 0 at hu
    unfold cubicK at hu
    split at hu
    · rename_i h
      obtain ⟨j,hj⟩ := h
      have hs := P.add (P.rev (hg u)) (hg v)
      rw [hj,←add_assoc,neg_add_cancel,zero_add] at hs
      exact P.edges _ _ _ hu hs
    contradiction
  let u : cube R := ⟨0,World.origin R⟩
  let v : cube R := ⟨x,hx⟩
  have he : e u = o := move_zero w o
  have hm := monotone G (fun _ => hk) (fun _ => le_rfl) (inner G e) (pair (e u) (e v))
  rw [inner_avg hi (fun _ => rfl),he] at hm
  exact (Suscept.pair_read (κ:=κ) (World.origin R) v).trans_le hm

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.periodic_dominates

