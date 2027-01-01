import OpeningConnect
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Int.Interval

/-! Counting interior cone points using integer heights. A cone point
can share its height with no other vertex. -/
noncomputable section
open IsingCover IsingCover.Graph FieldParity Finset
open scoped Classical
namespace Opening

variable {V E X : Type*} [NormedAddCommGroup X]
  {p : V → X} {z : V → ℤ} {B : ℝ} {D C : Finset V} {x : V} {n s : ℤ}

def Chart (p : V → X) (z : V → ℤ) := ∀ x y, z x = z y → p x = p y → x = y

def Cone (p : V → X) (z : V → ℤ) (B : ℝ) (C : Finset V) (x : V) :=
  x ∈ C ∧ ∀ y ∈ C, ‖p y - p x‖ ≤ B * |(z y:ℝ) - (z x:ℝ)|

def tips (p : V → X) (z : V → ℤ) (B : ℝ) (C : Finset V) :=
  C.filter (Cone p z B C)

def middle (z : V → ℤ) (n s : ℤ) (x : V) := s ≤ z x ∧ z x + s < n

def core (p : V → X) (z : V → ℤ) (n s : ℤ) (B : ℝ) (C : Finset V) :=
  (tips p z B C).filter (middle z n s)

theorem in_tips : x ∈ tips p z B C ↔ Cone p z B C x := by
  rw [tips,mem_filter]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

theorem in_core : x ∈ core p z n s B C ↔ Cone p z B C x ∧ middle z n s x := by
  rw [core,mem_filter,in_tips]

theorem Cone.unique (h : Cone p z B C x) (hp : Chart p z) :
    Singleton C z x := by
  refine ⟨h.1,fun y hy he => hp y x he ?_⟩
  have hw := h.2 y hy
  simpa [he,sub_eq_zero] using hw

theorem lost (hp : Chart p z) (hz : ∀ v, 0 ≤ z v ∧ z v < n) (hs : 0 ≤ s) :
    (tips p z B C).card ≤ (core p z n s B C).card + 2*s.toNat := by
  let F := tips p z B C \ core p z n s B C
  have hF : F.card ≤ (Ico (0:ℤ) s ∪ Ico (n-s) n).card := by
    apply card_le_card_of_injOn z
    · intro x hx
      obtain ⟨hi,hj⟩ := mem_sdiff.mp hx
      have ht := in_tips.mp hi
      have hb := hz x
      rw [in_core] at hj
      simp only [mem_coe,mem_union,mem_Ico]
      have hn : ¬middle z n s x := fun h => hj ⟨ht,h⟩
      unfold middle at hn
      omega
    · intro x hx y hy he
      exact ((in_tips.mp (mem_sdiff.mp hy).1).unique hp).2 x
        (in_tips.mp (mem_sdiff.mp hx).1).1 he
  have hu := hF.trans (card_union_le _ _)
  rw [Int.card_Ico,Int.card_Ico] at hu
  have hh : (core p z n s B C) ⊆ tips p z B C := filter_subset _ _
  have hr : F.card = (tips p z B C).card - (core p z n s B C).card :=
    card_sdiff_of_subset hh
  omega

def Faces (G : Graph V E) (h : Finset E) (z : V → ℤ) (n : ℤ) :=
  ∀ e ∈ h, (z (G.src e) = 0 ∨ z (G.src e) = n-1) ∧
    (z (G.dst e) = 0 ∨ z (G.dst e) = n-1)

theorem core_old {G : Graph V E} {H : Finset E} (hf : Faces G H z n)
    (hg : Hull G H D C) (hs : 0 < s) :
    core p z n s B C ⊆ D := by
  intro x hx
  obtain ⟨ht,hlo,hhi⟩ := in_core.mp hx
  rcases mem_union.mp (hg.location ht.1) with hh|hh
  · rcases mem_union.mp hh with hd|hh
    · exact hd
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hh
      have := (hf e he).1
      omega
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hh
    have := (hf e he).2
    omega

end Opening
#print axioms Opening.in_tips
#print axioms Opening.in_core
#print axioms Opening.Cone.unique
#print axioms Opening.lost
#print axioms Opening.core_old
