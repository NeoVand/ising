import SlabTorusChart

/-! Estimates on an arbitrary rectangular cubic torus with arbitrary seam displacement. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open FieldGlue.Box FieldGlue.Close
open scoped Classical
variable {κ h : ℝ} {t a b R d : ℕ} [NeZero t] [NeZero a] [NeZero b]


def edgeAxis (p : Cubic × Cubic) :=
  if h : ∃ j, p.2 = p.1 + axis j then h.choose else (0:Fin 3)

theorem edge_read {x y : Cubic} {j : Fin 3} (he : y = x + axis j) :
    edgeAxis (x,y) = j := by
  have h : ∃ i, y = x + axis i := ⟨j,he⟩
  rw [edgeAxis,dite_eq_left h]
  have hu := add_left_cancel (h.choose_spec.symm.trans he)
  by_contra hn
  have hh := congrFun hu h.choose
  simp [axis,hn] at hh

theorem tile_wall (ht : 2*(R+1) < t) (ha : 2*(R+1) < a) (hb : 2*(R+1) < b)
    (w : Plane a b) (o : Pt t a b) (κ h : ℝ) :
    (wall (lattice t w κ h) (boxPlace ht ha hb w o)).card ≤ (sides R).card := by
  let e := boxPlace ht ha hb w o
  let f := fun p : Cubic × Cubic => (torusMove w o p.1,edgeAxis p)
  refine le_trans (b:=(sides R |>.image f).card) (card_le_card ?_) card_image_le
  intro i hi
  have hk : κ ≠ 0 := (mem_filter.mp hi).2.1
  have hl := tile_outer ht ha hb w o i hi
  have hv (x y : Cubic) (he : y = x + axis i.2) (hs : i.1 = torusMove w o x)
      (hn : ¬(x ∈ cube R ↔ y ∈ cube R)) : i ∈ (sides R).image f := by
    have hc : edgeWindow (cubicK κ) (cube R) (x,y) := by
      refine ⟨?_,hn⟩
      change cubicK κ x y ≠ 0
      rw [cubicK,ite_eq_left (show ∃ j, y = x + axis j from ⟨_,he⟩)]
      exact hk
    exact mem_image.mpr ⟨(x,y),sides_cover R _ hc,Prod.ext hs.symm (edge_read he)⟩
  by_cases hs : i.1 ∈ Set.range e
  · obtain ⟨u,hu⟩ := hs
    exact hv _ _ rfl hu.symm (fun hh => (hl u).1 hu.symm (hh.mp u.property))
  have hd : advance w i.1 i.2 ∈ Set.range e := by
    by_contra h'
    exact (mem_filter.mp hi).2.2 (iff_of_false hs h')
  obtain ⟨u,hu⟩ := hd
  exact hv _ _ (sub_add_cancel u.val (axis i.2)).symm
    (back_source w o _ _ _ hu.symm) (fun hh => (hl u).2 hu.symm (hh.mpr u.property))

def cube_buffer {D : Finset Cubic} (ha : ∀ u ∈ D, radius u + d+1 ≤ R) :
    Buffer D (cube R) d where
  q x := max ((R:ℤ)+1 - radius x) 0
  lip := by
    intro u v hv
    have hu : cubicK 1 u v ≠ 0 := by simp [cubicK,hv]
    have := radius_step u v hu
    dsimp only
    omega
  zero := by
    intro u hu
    rw [cube_mem] at hu
    omega
  high := by
    intro u hu
    have := ha u hu
    omega

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.tile_wall
#print axioms FieldParity.Local.Zero.cube_buffer

