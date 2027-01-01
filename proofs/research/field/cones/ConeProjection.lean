import ConeRanks
import ConeStitch

/-! A projected connectedness argument for almost-cones. Clip the lower
and upper exterior to two representative points. Then every step of the
projected graph has bounded size and only the intervening ranks count. -/
noncomputable section
open Finset IsingCover
open scoped Classical
namespace ConeMass

variable {V E P : Type} {G : Graph V E} {O : E → Prop} {v w : V}

theorem Path.iff (p : Path G O v w) (A : V → Prop)
    (h : ∀ e, O e → (A (G.src e) ↔ A (G.dst e))) : A v ↔ A w := by
  induction p with
  | refl => exact Iff.rfl
  | step e he => exact h e he
  | symm _ h => exact h.symm
  | trans _ _ a b => exact a.trans b

variable [Fintype E] {x : Mark V E} {A : Finset V} {C : ℝ}

/-- Number of distinct values, even if a path revisits a site many times. -/
theorem distinct (h : Valid G A x) (f : V → ℝ) (hc : 0 ≤ C)
    (hs : ∀ e, occupied x.2 e → |f (G.src e)-f (G.dst e)| ≤ C)
    (z : V) (hz : z ∈ x.1) (hf : f z = 0) (v : V) (hv : v ∈ x.1) :
    f v ≤ ((x.1.image f).card:ℝ)*C := by
  let I := x.1.image f
  let S := fun u => I.filter (· < f u)
  have hp (n : ℕ) (u : V) (hu : u ∈ x.1) (he : (S u).card = n) : f u ≤ (n:ℝ)*C := by
    induction n using Nat.strong_induction_on generalizing u with
    | h n ih =>
      rcases le_or_gt (f u) 0 with h₀|h₀
      · exact h₀.trans (by positivity)
      have ht : ∃ w ∈ x.1, f w < f u ∧ f u ≤ f w+C := by
        by_contra! hn
        have hp := (h.connected _ hz _ hu).iff (fun y => f y < f u) (by
          intro e ho
          obtain ⟨ha,hb⟩ := h.contained _ ho
          obtain ⟨hl,hr⟩ := abs_le.mp (hs e ho)
          constructor
          · intro he
            linarith only [hl,hn _ ha he]
          · intro he
            linarith only [hr,hn _ hb he])
        exact (lt_irrefl _) (hp.mp (hf.trans_lt h₀))
      obtain ⟨w,hw,h₁,h₂⟩ := ht
      have hj : (S w).card < n := by
        rw [←he]
        apply card_lt_card
        refine ⟨fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,
          (mem_filter.mp ha).2.trans h₁⟩,?_⟩
        intro hh
        exact (lt_irrefl _) (mem_filter.mp (hh
          (mem_filter.mpr ⟨mem_image_of_mem f hw,h₁⟩))).2
      have hj' : ((S w).card:ℝ)+1 ≤ n := by exact_mod_cast hj
      linarith only [h₂,ih _ hj w hw rfl,mul_le_mul_of_nonneg_right hj' hc]
  exact (hp _ v hv rfl).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hc)

namespace Rise
variable {F : V → ℤ} {D I : Finset V} {z : V}

theorem ceiling (hv : v ∈ D) (I : Finset V) (F : V → ℤ) :
    ∃ w, F v ≤ F w ∧ rank F I w ≤ rank F I v ∧ (w ∈ I ∨ ∀ u ∈ D, F u ≤ F w) := by
  by_cases he : (I.filter fun u => F v ≤ F u).Nonempty
  · obtain ⟨w,hw,hm⟩ := exists_min_image _ F he
    obtain ⟨hw,hf⟩ := mem_filter.mp hw
    refine ⟨w,hf,?_,.inl hw⟩
    apply card_le_card
    intro i hi
    obtain ⟨ha,hb⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨ha,lt_of_not_ge fun hu => hb.not_ge (hm _ (mem_filter.mpr ⟨ha,hu⟩))⟩
  obtain ⟨w,_,hw⟩ := exists_max_image D F ⟨v,hv⟩
  refine ⟨w,hw _ hv,?_,.inr hw⟩
  apply card_le_card
  intro i hu
  obtain ⟨ha,_⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨ha,lt_of_not_ge fun hh => he ⟨i,mem_filter.mpr ⟨ha,hh⟩⟩⟩

def clip (F : V → ℤ) (z w u : V) := if F u ≤ F z then z else if F w < F u then w else u

theorem clip_values (hz : z ∈ I) (hw : rank F I w ≤ rank F I v)
    (g : V → ℝ) (D : Finset V) :
    (D.image (g ∘ clip F z w)).card ≤
      (slab D (rank F I) (rank F I z) (rank F I v)).card + 2 := by
  let U := slab D (rank F I) (rank F I z) (rank F I v)
  have hs : D.image (g ∘ clip F z w) ⊆ insert (g z) (insert (g w) (U.image g)) := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    rw [Function.comp_apply,clip]
    split
    · exact mem_insert_self ..
    apply mem_insert_of_mem
    split
    · exact mem_insert_self ..
    rename_i hlo hhi
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr
      ⟨hu,strict hz (not_le.mp hlo),(mono I (not_lt.mp hhi)).trans hw⟩))
  have h₁ := card_insert_le (g z) (insert (g w) (U.image g))
  have h₂ := card_insert_le (g w) (U.image g)
  exact (card_le_card hs).trans (h₁.trans (Nat.add_le_add_right
    (h₂.trans (Nat.add_le_add_right card_image_le 1)) 1))

end Rise
end ConeMass
#print axioms ConeMass.distinct
#print axioms ConeMass.Rise.clip_values
