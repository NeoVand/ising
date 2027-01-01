import RenewWitness

/-! A cut may be witnessed by a union of free components without
naming a distinguished component. This formulation allows several
components, including components disjoint from both source sets. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (G : Graph V E) (z : Config V E) {A B : Finset V}

def freeUnion (D : Finset V) :=
  ∀ u ∈ D, Free G z (rep G z u) ∧ block G z u ⊆ D

omit [Fintype E] in
theorem witness_union {D : Finset V} (hf : freeUnion G z D)
    (ho : Odd (B ∩ D).card) : Witness G z B := by
  let t := fun v => decide (v ∈ D)
  have ht : Valid G z t := by
    rintro (v|e) he
    · change t v = false
      exact decide_eq_false (fun h => he ((hf v h).1 v rfl))
    change t (G.src e) = t (G.dst e)
    have hm : G.src e ∈ D ↔ G.dst e ∈ D := by
      constructor
      · intro h
        exact (hf _ h).2 ((mem_block _ _ _ _).mpr (edge_rep G z he).symm)
      intro h
      exact (hf _ h).2 ((mem_block _ _ _ _).mpr (edge_rep G z he))
    simp [t,hm]
  refine ⟨t,ht,?_⟩
  have he : source B t = ∏ _ ∈ B ∩ D, (-1:ℝ) := by
    unfold source
    rw [←prod_subset (inter_subset_left : B ∩ D ⊆ B)]
    · exact prod_congr rfl (fun v hv => by simp [t,(mem_inter.mp hv).2,ε])
    intro v hv hn
    have ht : v ∉ D := fun h => hn (mem_inter.mpr ⟨hv,h⟩)
    simp [t,ht,ε]
  rw [he,prod_const,ho.neg_one_pow]
  norm_num

omit [Fintype E] in
theorem cut_iff_union (B : Finset V) :
    cutWitness G z B ↔ ∃ D, freeUnion G z D ∧ Odd (B ∩ D).card := by
  constructor
  · rintro ⟨v,hf,ho⟩
    refine ⟨block G z v,?_,ho⟩
    intro u hu
    have hv := (mem_block _ _ _ _).mp hu
    refine ⟨hv.symm ▸ hf,?_⟩
    intro y hy
    exact (mem_block _ _ _ _).mpr (((mem_block _ _ _ _).mp hy).trans hv)
  rintro ⟨D,hf,ho⟩
  exact (witness_iff_cut G z B).mp (witness_union G z hf ho)

theorem free_union_bound (hk : ∀ i, 0 ≤ G.K i) (hh : ∀ v, 0 ≤ G.h v)
    (hd : Disjoint A B) (hb : Odd B.card) :
    (∑ z : Config V E with Parity G z (source (A ∪ B)) ∧
        ∃ D, freeUnion G z D ∧ B ⊆ D, mass G z) / G.Z^2 ≤
      ∑ u ∈ A, ∑ v ∈ B, G.covariance u v := by
  apply le_trans _ (free_cover_bound G hk hh hd hb)
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => mass_nonneg G hk hh z)
  intro a ha
  obtain ⟨hp,D,hf,hD⟩ := (mem_filter.mp ha).2
  exact mem_filter.mpr ⟨mem_univ _,hp,fun v hv => (hf v (hD hv)).1⟩

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.cut_iff_union
#print axioms FieldParity.Local.Zero.free_union_bound
