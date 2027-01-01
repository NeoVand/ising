import ConeNewman

/-! Component parity witnesses, including witnesses carried by
several disjoint free components. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V]
  (G : Graph V E) (z : Config V E) {A B : Finset V}

/-- The source B meets at least one free component an odd number of times. -/
def cutWitness (B : Finset V) :=
  ∃ v : V, Free G z (rep G z v) ∧ Odd (B ∩ block G z v).card

theorem mark_odd {v : V} (hf : Free G z (rep G z v))
    (ho : Odd (B ∩ block G z v).card) : Witness G z B := by
  refine ⟨_,valid_mark G z hf,?_⟩
  have he : source B (mark G z (rep G z v)) = ∏ _ ∈ B ∩ block G z v, (-1:ℝ) := by
    unfold source
    rw [← prod_subset (inter_subset_left : B ∩ block G z v ⊆ B)]
    · apply prod_congr rfl
      intro i hi
      have hm := (mem_block _ _ _ _).mp (mem_inter.mp hi).2
      simp [mark,hm,ε]
    intro i hi hn
    have hm : rep G z i ≠ rep G z v :=
      fun h => hn (mem_inter.mpr ⟨hi,(mem_block _ _ _ _).mpr h⟩)
    simp [mark,hm,ε]
  rw [he,prod_const,ho.neg_one_pow]
  norm_num

theorem witness_iff_cut (B : Finset V) : Witness G z B ↔ cutWitness G z B := by
  constructor
  · rintro ⟨t,ht,he⟩
    by_contra hn
    apply he
    unfold source
    rw [←prod_fiberwise B (rep G z) (fun i => ε (t i))]
    apply prod_eq_one
    intro r _
    let S := B.filter (fun i => rep G z i = r)
    have hs : (∏ i ∈ S, ε (t i)) = ∏ _ ∈ S, ε (t r) := by
      apply prod_congr rfl
      intro i hi
      rw [←constant_label G z ht i,(mem_filter.mp hi).2]
    rw [hs,prod_const]
    cases hr : t r with
    | false => simp [ε]
    | true =>
      have hf := free_label G z ht hr
      have hv : Even S.card := by
        by_contra! hu
        have ho := Nat.not_even_iff_odd.mp hu
        obtain ⟨v,hv⟩ := card_pos.mp ho.pos
        have hr' := (mem_filter.mp hv).2
        have he : B ∩ block G z v = S := by
          ext i
          simp only [S,mem_inter,mem_block,hr',mem_filter]
        exact hn ⟨v,hr'.symm ▸ hf,he.symm ▸ ho⟩
      exact hv.neg_one_pow
  rintro ⟨v,hf,ho⟩
  exact mark_odd G z hf ho

omit [Fintype V] [DecidableEq V] in
theorem witness_cover (hb : Odd B.card) (hf : ∀ v ∈ B, Free G z (rep G z v)) :
    Witness G z B := by
  let t := fun v => decide (Free G z (rep G z v))
  have ht : Valid G z t := by
    rintro (v|e) he
    · change t v = false
      exact decide_eq_false (show ¬Free G z (rep G z v) from fun hs => he (hs v rfl))
    change t (G.src e) = t (G.dst e)
    simp only [t,edge_rep G z he]
  refine ⟨t,ht,?_⟩
  have he : source B t = ∏ _ ∈ B, (-1:ℝ) := by
    apply prod_congr rfl
    intro v hv
    simp [t,hf v hv,ε]
  rw [he,prod_const,hb.neg_one_pow]
  norm_num

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.witness_iff_cut
#print axioms FieldParity.Local.Zero.witness_cover
