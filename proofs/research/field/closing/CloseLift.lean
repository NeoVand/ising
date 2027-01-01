import CloseBuffer
import CloseBulk

/-! A local lift of a finite chart. Completeness at nonboundary
vertices suffices to extend every buffered height to the ambient graph. -/
noncomputable section
namespace FieldGlue.Close
open Finset Real IsingCover FieldParity.Local IsingWind.Flat
open scoped Classical
variable {V E : Type} [Fintype E] [DecidableEq V]
variable {G : Graph V E} {κ h : ℝ} {D Λ : Finset Cubic} {d : ℕ} {A : Finset V}

structure Chart (G : Graph V E) (κ : ℝ) (Λ : Finset Cubic) where
  e : Λ ↪ V
  patch : Patch G e (boxK (cubicK κ) Λ)
  border : ∀ i ∈ wall G e, ∀ u, G.src i = e u ∨ G.dst i = e u →
    ∃ v, v ∉ Λ ∧ ∃ j, (v = u.val + TilePressure.axis j ∨ u.val = v + TilePressure.axis j)

namespace Chart
variable (H : Chart G κ Λ)

def pull (v : V) : Cubic :=
  if hv : ∃ u, H.e u = v then hv.choose.val else 0

def push (q : Cubic → ℤ) (v : V) :=
  if hv : ∃ u, H.e u = v then q hv.choose.val else 0

def Placed (A : Finset V) := ∀ v ∈ A, v ∈ Set.range H.e

@[simp] theorem pull_image (u : Λ) : H.pull (H.e u) = u.val := by
  have hv : ∃ v, H.e v = H.e u := ⟨u,rfl⟩
  rw [pull,dite_eq_left hv,H.e.injective hv.choose_spec]

@[simp] theorem push_image (q : Cubic → ℤ) (u : Λ) : H.push q (H.e u) = q u.val := by
  have hv : ∃ v, H.e v = H.e u := ⟨u,rfl⟩
  rw [push,dite_eq_left hv,H.e.injective hv.choose_spec]

theorem push_out (q : Cubic → ℤ) (u : V) (hu : u ∉ Set.range H.e) : H.push q u = 0 := by
  change ¬ ∃ v, H.e v = u at hu
  rw [push,dite_eq_right hu]

theorem back (ha : H.Placed A) : ((A.image H.pull).subtype (· ∈ Λ)).map H.e = A := by
  ext v
  rw [mem_map]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨w,hw,he⟩ := mem_image.mp (mem_subtype.mp hu)
    obtain ⟨z,rfl⟩ := ha _ hw
    rw [pull_image] at he
    rwa [← show z = u from Subtype.ext he]
  · intro hv
    obtain ⟨u,rfl⟩ := ha v hv
    exact ⟨u,mem_subtype.mpr (mem_image.mpr ⟨_,hv,H.pull_image u⟩),rfl⟩

theorem edge_low (B : Buffer D Λ d) (i : E) (hi : i ∈ wall G H.e)
    (u : Λ) (hu : G.src i = H.e u ∨ G.dst i = H.e u) :
    B.q u.val ≤ 1 ∧ 0 ≤ B.q u.val + 1 := by
  obtain ⟨v,hv,j,he⟩ := H.border i hi u hu
  have hz := B.zero _ hv
  rcases he with he|he
  · have := B.lip u.val v ⟨j,he⟩
    omega
  · have := B.lip v u.val ⟨j,he⟩
    omega

theorem push_height (B : Buffer D Λ d) : Height G (H.push B.q) := by
  intro i hi
  by_cases hu : G.src i ∈ Set.range H.e
  · by_cases hv : G.dst i ∈ Set.range H.e
    · obtain ⟨u,he⟩ := hu
      obtain ⟨v,hf⟩ := hv
      rw [← he,← hf,push_image,push_image]
      apply B.lip
      have ht := H.patch.matchK u v i hi he.symm hf.symm
      by_contra hn
      exact hi (ht.trans (by unfold boxK; simp [cubicK,hn]))
    · have hw : i ∈ wall G H.e :=
        mem_filter.mpr ⟨mem_univ _,hi,fun h => hv (h.mp hu)⟩
      obtain ⟨u,he⟩ := hu
      rw [← he,push_image,H.push_out _ _ hv,zero_add]
      exact H.edge_low B i hw u (Or.inl he.symm)
  · rw [H.push_out _ _ hu]
    by_cases hv : G.dst i ∈ Set.range H.e
    · have hw : i ∈ wall G H.e :=
        mem_filter.mpr ⟨mem_univ _,hi,fun h => hu (h.mpr hv)⟩
      obtain ⟨v,hf⟩ := hv
      rw [← hf,push_image,zero_add]
      exact (H.edge_low B i hw v (Or.inr hf.symm)).symm
    · rw [H.push_out _ _ hv]
      omega

end Chart
end FieldGlue.Close
#print axioms FieldGlue.Close.Chart.pull_image
#print axioms FieldGlue.Close.Chart.push_image
#print axioms FieldGlue.Close.Chart.push_out
#print axioms FieldGlue.Close.Chart.back
#print axioms FieldGlue.Close.Chart.edge_low
#print axioms FieldGlue.Close.Chart.push_height

