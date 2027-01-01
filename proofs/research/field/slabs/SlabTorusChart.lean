import SlabTorusPatch
import SlabConversePatch

/-! Estimates on an arbitrary rectangular cubic torus with arbitrary seam displacement. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open FieldGlue.Box FieldGlue.Close
open scoped Classical
variable {κ h : ℝ} {t a b R d : ℕ} [NeZero t] [NeZero a] [NeZero b]


variable (ht : 2*(R+1) < t) (ha : 2*(R+1) < a) (hb : 2*(R+1) < b)
  (w : Plane a b) (o : Pt t a b)

def boxPlace : cube R ↪ Pt t a b :=
  ⟨fun v => torusMove w o v.val,fun u v he => Subtype.ext
    (move_inj w o (by omega : 2*R < t) (by omega) (by omega) u.property v.property he)⟩

theorem tile_patch (κ h : ℝ) :
    Patch (lattice t w κ h) (boxPlace ht ha hb w o) (boxK (cubicK κ) (cube R)) := by
  let P := periodic κ w (show 2 < t by omega) (show 2 < a by omega) (show 2 < b by omega)
  have hc : P.clear (R+1) := periodic_clear κ w ht ha hb (by omega) (by omega) (by omega)
  let e := boxPlace ht ha hb w o
  have hg (u : cube R) : P.go o (e u) u.val := rfl
  constructor
  · intro u v i hi h₁ h₂
    obtain ⟨he,j,hj⟩ := P.live i hi
    change (lattice t w κ 0).src i = e u at h₁
    change (lattice t w κ 0).dst i = e v at h₂
    rw [h₁,h₂] at hj
    have hs : v.val = u.val + axis j := hc (World.sub (Nat.le_succ _) v.property)
      (World.plus u.property (World.unit _)) (hg v) (P.add (hg u) hj)
    change (lattice t w κ 0).K i = cubicK κ u.val v.val
    rw [he,cubicK,ite_eq_left (show ∃ j, v.val = u.val + axis j from ⟨j,hs⟩)]
  intro u v hu
  change cubicK κ u.val v.val ≠ 0 at hu
  unfold cubicK at hu
  split at hu
  · rename_i h'
    obtain ⟨j,hj⟩ := h'
    have hs := P.add (P.rev (hg u)) (hg v)
    rw [hj,←add_assoc,neg_add_cancel,zero_add] at hs
    exact P.edges _ _ _ hu hs
  contradiction

theorem forward_source (j : Fin 3) (x : Cubic) :
    torusMove w o (x + axis j) = advance w (torusMove w o x) j := by
  rw [←move_add,move_axis]

theorem back_source (j : Fin 3) (p : Pt t a b) (x : Cubic)
    (he : advance w p j = torusMove w o x) :
    p = torusMove w o (x - axis j) := by
  rw [sub_eq_add_neg,←move_add,←he,←move_axis,move_add,add_neg_cancel,move_zero]

theorem tile_outer (i : Edge t a b)
    (hi : i ∈ wall (lattice t w κ h) (boxPlace ht ha hb w o)) (u : cube R) :
    (i.1 = torusMove w o u.val → u.val + axis i.2 ∉ cube R) ∧
    (advance w i.1 i.2 = torusMove w o u.val → u.val - axis i.2 ∉ cube R) := by
  have hn := (mem_filter.mp hi).2.2
  constructor
  · intro he hm
    apply hn
    refine iff_of_true ⟨u,he.symm⟩ ⟨⟨_,hm⟩,?_⟩
    change torusMove w o (u.val + axis i.2) = advance w i.1 i.2
    rw [forward_source,he]
  intro he hm
  apply hn
  exact iff_of_true ⟨⟨_,hm⟩,(back_source w o _ _ _ he).symm⟩ ⟨u,he.symm⟩

def tile_chart (κ h : ℝ) : FieldGlue.Close.Chart (lattice t w κ h) κ (cube R) where
  e := boxPlace ht ha hb w o
  patch := tile_patch ht ha hb w o κ h
  border := by
    intro i hi u hu
    rcases hu with hu|hu
    · exact ⟨_,(tile_outer ht ha hb w o i hi u).1 hu, i.2, Or.inl rfl⟩
    exact ⟨_,(tile_outer ht ha hb w o i hi u).2 hu,i.2,Or.inr (sub_add_cancel _ _).symm⟩

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.tile_patch
#print axioms FieldParity.Local.Zero.tile_chart

