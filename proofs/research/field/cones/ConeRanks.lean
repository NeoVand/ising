import ConeGeometry
import Mathlib.Data.Int.Interval

/-! One-sided maximal estimate after compressing the height coordinate
to the ranks of the narrow anchors. No gap vertices are counted twice. -/
noncomputable section
open Finset
open scoped Classical
namespace ConeMass

variable {V : Type}

def slab (D : Finset V) (f : V → ℕ) (i j : ℕ) := D.filter fun v => i < f v ∧ f v ≤ j
def Bad (D : Finset V) (f : V → ℕ) (M i : ℕ) :=
  ∃ j, i < j ∧ M*(j-i) < (slab D f i j).card

theorem maximal {M : ℕ} (f : V → ℕ) (X : Finset ℕ) (D : Finset V)
    (h : ∀ i ∈ X, Bad D f M i) : M*X.card ≤ D.card := by
  induction X using Finset.strongInductionOn generalizing D with
  | _ X ih =>
    by_cases he : X.Nonempty
    · let i := X.min' he
      have hi : i ∈ X := X.min'_mem he
      obtain ⟨j,hj,hs⟩ := h i hi
      let Y := X.filter (j ≤ ·)
      let E := D.filter fun v => j < f v
      have hY : Y ⊂ X := ⟨filter_subset _ _,fun hh => hj.not_ge (mem_filter.mp (hh hi)).2⟩
      have hu (k : ℕ) (hk : k ∈ Y) : Bad E f M k := by
        obtain ⟨hX,hle⟩ := mem_filter.mp hk
        obtain ⟨t,ht,hh⟩ := h k hX
        refine ⟨t,ht,hh.trans_le (card_le_card ?_)⟩
        intro v hv
        obtain ⟨hv,h₁,h₂⟩ := mem_filter.mp hv
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hv,hle.trans_lt h₁⟩,h₁,h₂⟩
      have hx : X.card ≤ j-i + Y.card := by
        have ha : X ⊆ Ico i j ∪ Y := by
          intro k hk
          rcases lt_or_ge k j with hu|hu
          · exact mem_union_left _ (mem_Ico.mpr ⟨X.min'_le _ hk,hu⟩)
          exact mem_union_right _ (mem_filter.mpr ⟨hk,hu⟩)
        simpa only [Nat.card_Ico] using (card_le_card ha).trans (card_union_le _ _)
      have hd : (slab D f i j).card + E.card ≤ D.card := by
        have he : Disjoint (slab D f i j) E := by
          exact disjoint_left.mpr (fun _ ha hb => (mem_filter.mp hb).2.not_ge
            (mem_filter.mp ha).2.2)
        rw [←card_union_of_disjoint he]
        exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      refine (Nat.mul_le_mul_left M hx).trans ?_
      rw [Nat.mul_add]
      exact (Nat.add_le_add hs.le (ih Y hY E hu)).trans hd
    · simp [not_nonempty_iff_eq_empty.mp he]

namespace Rise
variable {I : Finset V} {F : V → ℤ} {z v : V}

def rank (F : V → ℤ) (I : Finset V) (z : V) := (I.filter fun u => F u < F z).card

theorem mono (I : Finset V) (h : F z ≤ F v) : rank F I z ≤ rank F I v :=
  card_le_card (fun _ hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2.trans_le h⟩)

theorem strict (hz : z ∈ I) (h : F z < F v) : rank F I z < rank F I v := by
  apply card_lt_card
  refine ⟨fun _ hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2.trans h⟩,?_⟩
  intro hu
  exact (lt_irrefl _) (mem_filter.mp (hu (mem_filter.mpr ⟨hz,h⟩))).2

theorem inj (hi : Set.InjOn F I) : Set.InjOn (rank F I) I := by
  intro z hz v hv he
  rcases lt_trichotomy (F z) (F v) with h|h|h
  · exact ((strict hz h).ne he).elim
  · exact hi hz hv h
  · exact ((strict hv h).ne he.symm).elim

theorem distance (hi : Set.InjOn F I) (h : F z ≤ F v) :
    ((rank F I v - rank F I z : ℕ) : ℝ) ≤ (F v : ℝ)-F z := by
  let S := I.filter fun u => F z ≤ F u ∧ F u < F v
  have hs : S.image F ⊆ Ico (F z) (F v) := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    exact mem_Ico.mpr (mem_filter.mp hu).2
  have hh : (S.card:ℤ) ≤ F v-F z := by
    rw [←Int.card_Ico_of_le _ _ h,←card_image_of_injOn
      (show Set.InjOn F S from hi.mono (filter_subset _ _))]
    exact_mod_cast card_le_card hs
  have he : (I.filter fun u => F u < F v) ⊆ S ∪ (I.filter fun u => F u < F z) := by
    intro u hu
    obtain ⟨hu,hv⟩ := mem_filter.mp hu
    rcases le_or_gt (F z) (F u) with h₀|h₀
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,h₀,hv⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hu,h₀⟩)
  have hc := (card_le_card he).trans (card_union_le _ _)
  unfold rank
  exact_mod_cast (show (((I.filter fun u => F u < F v).card -
    (I.filter fun u => F u < F z).card : ℕ) : ℤ) ≤ F v - F z by omega)

def bad (F : V → ℤ) (I D : Finset V) (M : ℕ) :=
  I.filter fun z => Bad D (rank F I) M (rank F I z)

theorem bad_card (hi : Set.InjOn F I) (D : Finset V) (M : ℕ) :
    M * (bad F I D M).card ≤ D.card := by
  rw [←card_image_of_injOn (show Set.InjOn (rank F I) (bad F I D M) from
    (inj hi).mono (filter_subset _ _))]
  apply maximal (rank F I)
  intro i hi
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  exact (mem_filter.mp hz).2

end Rise
end ConeMass
#print axioms ConeMass.maximal
#print axioms ConeMass.Rise.distance
#print axioms ConeMass.Rise.bad_card
