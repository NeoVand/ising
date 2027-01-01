import WindShape

/-!
# Existence of the odd minimizers for fixed cubic refinements
-/
open IsingCover.Periodic IsingCost Filter
open scoped Classical Topology
noncomputable section
namespace IsingWind.Flat

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [ProperSpace A]
  {Λ : AddSubgroup A}

omit [NormedSpace ℝ A] in
theorem min_odd (X : Cell Λ) (c : Character Λ) :
    ∃ l : Λ, c.bit l = true ∧ ∀ t : Λ, c.bit t = true → ‖(l:A)‖ ≤ ‖(t:A)‖ := by
  obtain ⟨u,hu,hb⟩ := c.nonzero
  let F := (finite_periods X.pos X.systole ‖u‖).toFinset
  let R := F.filter (fun l : Λ => c.bit l = true)
  have hne : R.Nonempty := by
    refine ⟨⟨u,hu⟩,Finset.mem_filter.mpr ⟨?_,hb⟩⟩
    apply (Set.Finite.mem_toFinset _).mpr
    exact le_refl ‖u‖
  obtain ⟨l,hl,hm⟩ := Finset.exists_min_image R (fun t : Λ => ‖(t:A)‖) hne
  obtain ⟨hf,hb⟩ := Finset.mem_filter.mp hl
  refine ⟨l,hb,fun t ht => ?_⟩
  by_cases h : ‖(t:A)‖ ≤ ‖u‖
  · exact hm _ (Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr h,ht⟩)
  have he := (Set.Finite.mem_toFinset (finite_periods X.pos X.systole ‖u‖)).mp hf
  exact le_trans (show ‖(l:A)‖ ≤ ‖u‖ from he) (le_of_not_ge h)

variable [IsClosed (Λ : Set A)] [CompactSpace (A ⧸ Λ)] {J : Type*} [Fintype J]
  {C : Bulk Cubic} {d : J → Cubic} {K : J → ℝ} {h : ℝ}
  {Δ : AddSubgroup Cubic} [∀ n, Fintype (Cubic ⧸ family Δ n)]
  [∀ n, DecidableEq (Cubic ⧸ family Δ n)]

theorem refine_exists (F : Embedding Δ Λ) (X : Cell Λ) (c : Character Λ)
    (hξ : ∀ x, C.ξ x = ‖F.φ x‖)
    (hi : LocalSpin (mesh F X c d) K h C) :
    ∃ v, Refinement C d K h Δ (next F c) v := by
  obtain ⟨l,hl,hm⟩ := min_odd X c
  have he : (l:A) ∈ Δ.map F.φ := by rw [F.image]; exact l.2
  obtain ⟨v,hv,he⟩ := AddSubgroup.mem_map.mp he
  refine ⟨v,.mk F X c hξ hi hv (by rwa [he]) ?_ rfl⟩
  intro u hu ho
  have hπ : F.φ u ∈ Δ.map F.φ := AddSubgroup.mem_map.mpr ⟨u,hu,rfl⟩
  rw [F.image] at hπ
  rw [hξ,hξ,he]
  exact hm ⟨_,hπ⟩ ho

end IsingWind.Flat
#print axioms IsingWind.Flat.min_odd
#print axioms IsingWind.Flat.refine_exists
