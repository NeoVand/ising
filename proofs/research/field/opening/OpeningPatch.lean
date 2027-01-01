import OpeningStrand

/-! Union of all source-repair paths. No independence, edge-disjointness
or even simplicity of the union is assumed. -/
noncomputable section
open IsingCover IsingCover.Graph FieldParity Finset
open scoped Classical
namespace Opening
variable {V E : Type*} {G : Graph V E} {z : V → ℤ} {g : Mask E}
  {n : ℤ} {u v : V} {W : ℕ}

theorem side_union (F : Frame G z g n u W) (endpt : E → V) (S : Finset E)
    (hp : ∀ i ∈ S, F.contains (endpt i)) :
    ∃ T : Finset E, T.card ≤ S.card*(2*W) ∧
      (∀ i ∈ S, Path G (onSet T) (endpt i) u) ∧
      ∀ e ∈ T, face G z g n e ∧ Path G (onSet T) (G.src e) u := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert i S he ih =>
    obtain ⟨T,hT,hx,hp'⟩ := ih (fun j hj => hp j (mem_insert_of_mem hj))
    obtain ⟨U,hU,hy,hq⟩ := F.strand (hp i (mem_insert_self _ _))
    refine ⟨T ∪ U,?_,?_,?_⟩
    · rw [card_insert_of_notMem he,add_mul,one_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add hT hU)
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact hy.enlarge subset_union_right
      · exact (hx j hj).enlarge subset_union_left
    · intro e hh
      rcases mem_union.mp hh with hh|hh
      · exact ⟨(hp' e hh).1,(hp' e hh).2.enlarge subset_union_left⟩
      · exact ⟨(hq e hh).1,(hq e hh).2.enlarge subset_union_right⟩

variable [Fintype E]

theorem face_mask {blocked : Mask E} (U : Frame G z blocked n u W) (V' : Frame G z blocked n v W)
    (hu : ∀ i, g i = true → U.contains (G.src i))
    (hv : ∀ i, g i = true → V'.contains (G.dst i)) :
    ∃ h, (sites h).card ≤ 4*(sites g).card*W ∧ Separate blocked h ∧ Faces G (sites h) z n ∧
      Anchored G h u v ∧ ∀ b, Routes G b g h u v := by
  obtain ⟨T,hT,ht,ht'⟩ := side_union U G.src (sites g) (fun i hi => hu i ((mem_sites _).mp hi))
  obtain ⟨S,hS,hs,hs'⟩ := side_union V' G.dst (sites g) (fun i hi => hv i ((mem_sites _).mp hi))
  have he (i) (hi : i ∈ T ∪ S) : face G z blocked n i := by
    rcases mem_union.mp hi with h|h
    · exact (ht' i h).1
    · exact (hs' i h).1
  have hu' : sites (onSet (T ∪ S)) = T ∪ S := by ext; simp [sites,onSet]
  refine ⟨onSet (T ∪ S),?_,?_,?_,?_,?_⟩
  · rw [hu']
    apply (card_union_le _ _).trans
    exact (Nat.add_le_add hT hS).trans (le_of_eq (by ring))
  · intro i hi
    exact decide_eq_false (fun hx => Bool.false_ne_true ((he i hx).1.symm.trans hi))
  · rw [hu']
    intro i hi
    have h := he i hi
    exact ⟨h.2.2,by rw [← h.2.1]; exact h.2.2⟩
  · intro i hi
    rcases mem_union.mp (show i ∈ T ∪ S from of_decide_eq_true hi) with hh|hh
    · exact Or.inl ((ht' i hh).2.enlarge subset_union_left)
    · exact Or.inr ((hs' i hh).2.enlarge subset_union_right)
  · intro b i _ hi
    exact ⟨(ht i ((mem_sites _).mpr hi)).enlarge subset_union_left,
      (hs i ((mem_sites _).mpr hi)).enlarge subset_union_right⟩

end Opening
#print axioms Opening.side_union
#print axioms Opening.face_mask
