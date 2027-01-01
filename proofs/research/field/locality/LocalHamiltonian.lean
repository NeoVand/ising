import LocalExpansion
import OpeningEscape
import GlueRestrict
import LocalJoint
noncomputable section
namespace FieldParity.Local
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open WindingBand SpinOverlap
open scoped Classical

theorem finite_exhaustion {κ h : ℝ} {Λ : Finset Cubic} {x : Cubic} (hx : x ∈ Λ)
    (hy : (0:Cubic) ∈ Λ) (hne : x ≠ 0) {r : ℕ} (hr : cube r ⊆ Λ) :
    CAt h (cubicK κ) x 0 Λ - ∑ z, ConeMass.weight (boxNet h (cubicK κ) Λ)
      (boundedRead x r Λ z) =
    ConeMass.Chart.mass (boxNet h (cubicK κ) Λ) {⟨x,hx⟩,⟨0,hy⟩}
      (fun z => ¬ z.1.image Subtype.val ⊆ cube r) := by
  rw [same_box _ _ hx hy]
  refine finite_split _ (fun he => hne (congrArg Subtype.val he)) _ (read_inj hr)
    (fun z => z.1.image Subtype.val ⊆ cube r) ?_ ?_
  · intro i
    refine ⟨i.val.val.read_valid i.val.property (i.property.trans hr) hx hy hne,?_⟩
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    simp only [boundedRead,Pattern.readAt,mem_subtype] at hu
    exact i.property hu
  · intro z hv hs
    obtain ⟨P,hp,he,hP⟩ := realizePattern hx hy hne hv
    exact ⟨⟨⟨P,hp⟩,he.symm ▸ hs⟩,hP⟩

/-- A computable geometric cutoff on the support of the marked cluster.
The terms themselves use infinite-volume deletion ratios. -/
theorem cube_remainder {κ h : ℝ} (hk : 0 ≤ κ) (hh : 0 ≤ h) {x : Cubic} (hx : x ≠ 0)
    (r : ℕ) :
    0 ≤ C h (cubicK κ) x 0 - partialMass κ h x r ∧
    C h (cubicK κ) x 0 - partialMass κ h x r ≤ 2 / (1 + cosh (2*h)^(r+2)) := by
  refine ⟨sub_nonneg.mpr (partial_le hk hh hx _),?_⟩
  apply le_of_tendsto ((limit_C _ _ hh (cubic_pos hk) x 0).sub (partial_limit hk hh x r))
  filter_upwards [eventually_ge_atTop (cube r),eventually_ge_atTop ({x,0}:Finset Cubic)]
    with Λ hL hxy
  have ha : x ∈ Λ := hxy (by simp)
  have hb : (0:Cubic) ∈ Λ := hxy (by simp)
  rw [finite_exhaustion ha hb hx hL]
  exact cube_escape hk hh hb (by simp) r

/-- Exact summation over finite connected source patterns on the infinite
nearest-neighbor lattice. Both the bulk observable and its deletion ratios
are defined as limits of finite Hamiltonian sums. -/
theorem bulk_components {κ h : ℝ} (hk : 0 ≤ κ) (hh : 0 < h) {x : Cubic} (hx : x ≠ 0) :
    HasSum (fun z : Source x => z.val.weight κ h) (C h (cubicK κ) x 0) :=
  complete_sum hk hh hx (fun r => (cube_remainder hk hh.le hx r).2)

end FieldParity.Local
#print axioms FieldParity.Local.finite_exhaustion
#print axioms FieldParity.Local.cube_remainder
#print axioms FieldParity.Local.bulk_components
#print axioms FieldParity.Local.physical_decay
#print axioms FieldParity.Local.from_geometry
