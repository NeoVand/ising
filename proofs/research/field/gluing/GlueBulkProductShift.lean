import LocalCubic

/-! Reindex a finite graph together with its source set. Site embeddings
give exact finite-box averages on the image. Bijections also preserve
the supremum over all finite boxes. -/
noncomputable section
namespace FieldParity.Local
open Finset IsingWind.Flat
open scoped Classical

variable {U : Type} [DecidableEq U] {k : U → U → ℝ}

def boxImage (e : U ↪ U) (Λ : Finset U) : Λ ↪ (Λ.map e) where
  toFun v := ⟨e v.val,mem_map.mpr ⟨_,v.property,rfl⟩⟩
  inj' := fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))

omit [DecidableEq U] in
theorem boxImage_onto (e : U ↪ U) (Λ : Finset U) :
    Function.Surjective (boxImage e Λ) := by
  intro v
  obtain ⟨u,hu,h⟩ := mem_map.mp v.property
  exact ⟨⟨u,hu⟩,Subtype.ext h⟩

theorem boxImage_sites (e : U ↪ U) (A Λ : Finset U) :
    (A.subtype (· ∈ Λ)).map (boxImage e Λ) = (A.map e).subtype (· ∈ Λ.map e) := by
  ext v
  obtain ⟨v,rfl⟩ := boxImage_onto e Λ v
  rw [mem_map',mem_subtype,mem_subtype]
  exact (mem_map' e).symm

omit [DecidableEq U] in
theorem boxImage_links (e : U ↪ U) (Λ : Finset U) :
    links (boxImage e Λ) = univ := by
  ext p
  obtain ⟨a,b⟩ := p
  obtain ⟨x,rfl⟩ := boxImage_onto e Λ a
  obtain ⟨y,rfl⟩ := boxImage_onto e Λ b
  exact iff_of_true (mem_map.mpr ⟨(x,y),mem_univ _,rfl⟩) (mem_univ _)

theorem moment_map (h : ℝ) (e : U ↪ U) (hk : ∀ u v, k (e u) (e v) = k u v)
    (A Λ : Finset U) :
    momentAt h k A Λ = momentAt h k (A.map e) (Λ.map e) := by
  unfold momentAt
  by_cases ha : A ⊆ Λ
  · rw [ite_eq_left ha,ite_eq_left (map_subset_map.mpr ha),← boxImage_sites]
    unfold boxNet
    rw [restrict_avg (boxImage e Λ) h (boxK k Λ) (boxK k (Λ.map e)) (fun u v => hk u.val v.val),
      boxImage_links,all_on]
  · rw [ite_eq_right ha,ite_eq_right (mt map_subset_map.mp ha)]

theorem bulk_map_le (h : ℝ) (e : U ↪ U) (hk : ∀ u v, k (e u) (e v) = k u v)
    (A : Finset U) : bulk h k A ≤ bulk h k (A.map e) := by
  apply ciSup_le
  intro Λ
  rw [moment_map h e hk]
  exact le_ciSup (box_bdd h k _) _

theorem bulk_equiv (h : ℝ) (e : U ≃ U) (hk : ∀ u v, k (e u) (e v) = k u v)
    (A : Finset U) : bulk h k (A.map e.toEmbedding) = bulk h k A := by
  apply le_antisymm _ (bulk_map_le h e.toEmbedding hk A)
  have hr (u v) : k (e.symm u) (e.symm v) = k u v := by
    simpa using (hk (e.symm u) (e.symm v)).symm
  have ht := bulk_map_le h e.symm.toEmbedding hr (A.map e.toEmbedding)
  have he : (A.map e.toEmbedding).map e.symm.toEmbedding = A := by
    ext v
    simp
  rwa [he] at ht

theorem covariance_equiv (h : ℝ) (e : U ≃ U) (hk : ∀ u v, k (e u) (e v) = k u v)
    (x y : U) : C h k (e x) (e y) = C h k x y := by
  have hp : pair (e x) (e y) = (pair x y).map e.toEmbedding := by
    by_cases he : x = y <;> simp [pair,he]
  have hs (v : U) : ({e v} : Finset U) = ({v} : Finset U).map e.toEmbedding := by simp
  rw [C,C,hp,hs x,hs y,bulk_equiv h e hk,bulk_equiv h e hk,bulk_equiv h e hk]

theorem covariance_swap (h : ℝ) (k : U → U → ℝ) (x y : U) :
    C h k x y = C h k y x := by
  have hp : pair x y = pair y x := by
    by_cases he : x = y
    · rw [he]
    simp [pair,he,Ne.symm he,pair_comm]
  rw [C,C,hp,mul_comm]

theorem bulk_translate (κ h : ℝ) (x y t : Cubic) :
    C h (cubicK κ) (x+t) (y+t) = C h (cubicK κ) x y := by
  refine covariance_equiv h (Equiv.addRight t) ?_ x y
  intro u v
  have he : (∃ j, v+t = u+t+TilePressure.axis j) ↔ (∃ j, v = u+TilePressure.axis j) := by
    simp only [add_right_comm u t,add_left_inj]
  simp only [cubicK,Equiv.coe_addRight,he]

theorem bulk_neg {κ h : ℝ} (_hk : 0 ≤ κ) (_hh : 0 ≤ h) (x : Cubic) :
    C h (cubicK κ) (-x) 0 = C h (cubicK κ) x 0 := by
  simpa using (bulk_translate κ h (-x) 0 x).symm.trans
    (covariance_swap h (cubicK κ) (-x+x) (0+x))

end FieldParity.Local
#print axioms FieldParity.Local.boxImage_onto
#print axioms FieldParity.Local.boxImage_sites
#print axioms FieldParity.Local.boxImage_links
#print axioms FieldParity.Local.moment_map
#print axioms FieldParity.Local.bulk_map_le
#print axioms FieldParity.Local.bulk_equiv
#print axioms FieldParity.Local.covariance_equiv
#print axioms FieldParity.Local.covariance_swap
#print axioms FieldParity.Local.bulk_translate
#print axioms FieldParity.Local.bulk_neg

