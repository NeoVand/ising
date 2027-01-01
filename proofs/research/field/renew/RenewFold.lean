import RenewFoldMirror

/-! Fold an arbitrary boundary mark into an axial free-cube test by
transverse reflection and one GKS concatenation. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}
variable {r : ℕ}
open Slabs (mir reflect)

theorem pair_at {Λ : Finset Cubic} (v w : Λ) :
    momentAt 0 (cubicK κ) (pair v.val w.val) Λ =
      avg (boxNet 0 (cubicK κ) Λ) (pair v w) := by
  have hu : pair v.val w.val ⊆ Λ := by
    unfold pair
    split
    · exact empty_subset _
    exact insert_subset v.property (singleton_subset_iff.mpr w.property)
  have he : (pair v.val w.val).subtype (· ∈ Λ) = pair v w := by
    ext j
    rw [mem_subtype]
    unfold pair
    simp only [Subtype.ext_iff]
    split <;> simp only [notMem_empty,mem_insert,mem_singleton,Subtype.ext_iff]
  rw [momentAt,ite_eq_left hu,he]

theorem fold_translate (hk : 0 < κ) {x : Cubic} (hx : x ∈ cube r) (y : Cubic) :
    momentAt 0 (cubicK κ) (pair y 0) (cube r) ≤
      momentAt 0 (cubicK κ) (pair (x+y) x) (cube (2*r)) := by
  let e := (Equiv.addLeft x).toEmbedding
  have he (u v) : cubicK κ (e u) (e v) = cubicK κ u v := by
    change cubicK κ (x+u) (x+v) = _
    simp only [cubicK,add_assoc,add_right_inj]
  have hp : (pair y 0).map e = pair (x+y) x := by
    have ha : (pair y 0).map e = pair (e y) (e 0) := by
      by_cases h : y = 0 <;> simp [pair,h,e]
    rw [ha]
    change pair (x+y) (x+0) = _
    rw [add_zero]
  rw [moment_map 0 e he,hp,two_mul]
  apply box_mono _ _ le_rfl (cubic_pos hk.le)
  intro v hv
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
  exact World.plus hx hu

theorem fold_mark (hk : 0 < κ) {z : Cubic} (hz : z ∈ shell r) :
    test κ r z ^ 2 ≤
      momentAt 0 (cubicK κ) (pair ((2*(r+1)) • axis 0) 0) (cube (2*(r+1))) := by
  obtain ⟨x,hx,hu,he⟩ := forward_mark (κ:=κ) hz
  have ha : x + mir x = (2*(r+1)) • axis 0 := by
    change x + reflect x = _
    ext i
    by_cases hi : i = 0
    · subst i
      simp [reflect,axis,hu]
      ring
    simp [axis,reflect,hi]
  let Λ := cube (2*(r+1))
  let o : Λ := ⟨0,World.origin _⟩
  let p : Λ := ⟨x,World.sub (by omega) hx⟩
  let q : Λ := ⟨x+mir x,by unfold Λ; rw [two_mul]; exact World.plus hx (mirror_cube hx)⟩
  have hl : test κ r x ≤ avg (boxNet 0 (cubicK κ) Λ) (pair p o) := by
    rw [← pair_at]
    exact box_mono _ _ le_rfl (cubic_pos hk.le) _ (World.sub (by omega))
  have hr : test κ r x ≤ avg (boxNet 0 (cubicK κ) Λ) (pair q p) := by
    rw [← pair_at,mirror_test x]
    exact fold_translate hk hx (mir x)
  rw [he,sq,← ha]
  apply (mul_le_mul hr hl (local_nonneg _ _ le_rfl (cubic_pos hk.le) _ _)
    (gks₁ _ (fun i => cubic_pos hk.le i.1.val i.2.val) (fun _ => le_rfl) _)).trans
  exact (join_pair (boxNet 0 (cubicK κ) Λ) (fun i => cubic_pos hk.le i.1.val i.2.val)
    (fun _ => le_rfl) q p o).trans_eq (pair_at q o).symm

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.fold_mark
