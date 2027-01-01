import OpeningRepair
/-! A connected output can gain at most one new site per added edge.
This avoids charging separately for both ends of a face path. -/
noncomputable section
open IsingCover IsingCover.Graph FieldParity Finset
open scoped Classical
namespace Opening

variable {V E : Type*} (G : Graph V E)
def Hull (s : Finset E) (D C : Finset V) :=
  ∀ T : Finset V, D ⊆ T → (∀ e ∈ s, G.src e ∈ T ↔ G.dst e ∈ T) → C ⊆ T

variable {G} {D C : Finset V} {s : Finset E}

theorem Hull.card (H : Hull G s D C) : C.card ≤ D.card + s.card := by
  induction s using Finset.strongInductionOn generalizing D with
  | _ s ih =>
    by_cases h : ∀ e ∈ s, G.src e ∈ D ↔ G.dst e ∈ D
    · exact (card_le_card (H D (Subset.refl _) h)).trans (Nat.le_add_right _ _)
    push Not at h
    obtain ⟨e,he,hcross⟩ := h
    obtain ⟨x,hx,hy⟩ : ∃ x, G.src e ∈ insert x D ∧ G.dst e ∈ insert x D := by
      by_cases h₁ : G.src e ∈ D
      · exact ⟨G.dst e, mem_insert_of_mem h₁, mem_insert_self _ _⟩
      · have h₂ : G.dst e ∈ D := (hcross.resolve_left (fun h => h₁ h.1)).2
        exact ⟨G.src e, mem_insert_self _ _, mem_insert_of_mem h₂⟩
    have H' : Hull G (s.erase e) (insert x D) C := by
      intro T hT hE
      apply H T ((subset_insert x D).trans hT)
      intro i hi
      by_cases h : i = e
      · subst i; exact iff_of_true (hT hx) (hT hy)
      · exact hE i (mem_erase.mpr ⟨h,hi⟩)
    have hbound := ih _ (erase_ssubset he) H'
    have hcard := card_erase_add_one he
    have hle := card_insert_le x D
    omega

theorem Hull.location (H : Hull G s D C) :
    C ⊆ D ∪ s.image G.src ∪ s.image G.dst := by
  apply H
  · exact (subset_union_left.trans subset_union_left)
  · intro e he
    exact iff_of_true (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ he)))
      (mem_union_right _ (mem_image_of_mem _ he))

variable [Fintype E] [Fintype V]

def region (G : Graph V E) (a : Config V E) (r : V) :=
  univ.filter fun x => rep G a x = r

def sites (h : Mask E) := univ.filter (fun e => h e = true)

variable {f h q : Mask E} {a : Config V E} {u r : V}

omit [Fintype E] in
theorem mem_region (x : V) : x ∈ region G a r ↔ rep G a x = r := by
  simp [region]

omit [Fintype V] in
theorem mem_sites (e : E) : e ∈ sites h ↔ h e = true := by simp [sites]

theorem splice_hull (hu : rep G a u = r) :
    let c : Config V E := asConfig (splice (inside G a r) f h q)
    Hull G (sites h) (region G a r) (region G c (rep G c u)) := by
  intro c T hD hE x hx
  have he : ∀ e, active (inside G c (rep G c u)) e = true →
      (G.src e ∈ T) = (G.dst e ∈ T) := by
    intro e ha
    apply propext
    by_cases hh : h e = true
    · exact hE e ((mem_sites _).mpr hh)
    have hi : splice (inside G a r) f h q e ≠ none := ((inside_active _ _ _ _).mp ha).1
    have hb : inside G a r e ≠ none := by
      intro hz
      apply hi
      simp [splice,hh,hz]
    obtain ⟨hp,hr⟩ := (inside_active G a r e).mp (decide_eq_true hb)
    exact iff_of_true (hD ((mem_region _).mpr hr))
      (hD ((mem_region _).mpr ((edge_rep G a hp).symm.trans hr)))
  have hx' := propagate (fun z => z ∈ T) he (u := x) (v := u) ((mem_region _).mp hx) rfl
  exact Eq.mpr hx' (hD ((mem_region _).mpr hu))

end Opening
#print axioms Opening.Hull.card
#print axioms Opening.Hull.location
#print axioms Opening.mem_region
#print axioms Opening.mem_sites
#print axioms Opening.splice_hull
