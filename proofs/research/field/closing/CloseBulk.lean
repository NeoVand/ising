import CloseSpin
import ClosePatch

/-! The physically normalized infinite deletion logarithm. Counts of
live bonds incident to a fixed set are uniform in the ambient box. -/
noncomputable section
namespace FieldGlue.Close
open Finset Real IsingCover FieldParity.Local IsingWind.Flat Filter Topology
open scoped Classical
variable {κ h : ℝ} {D Λ Ω : Finset Cubic}

def F (κ h : ℝ) (D : Finset Cubic) := log (FieldParity.Local.tau κ h D)
def FAt (κ h : ℝ) (D Λ : Finset Cubic) :=
  pot (boxNet h (cubicK κ) Λ) (D.subtype (· ∈ Λ))

theorem FAt_limit (hk : 0 ≤ κ) (hh : 0 ≤ h) (D : Finset Cubic) :
    Tendsto (FAt κ h D) atTop (𝓝 (F κ h D)) := by
  obtain ⟨z,hz,hlim⟩ := tau_limit hk hh D
  have ht : FieldParity.Local.tau κ h D = z := tendsto_nhds_unique (tau_tendsto hk hh D) hlim
  rw [F,ht]
  apply (hlim.log hz.ne').congr'
  filter_upwards with Λ
  exact (log_tau _ _).symm

theorem patch_inc (hL : Λ ⊆ Ω) (κ h : ℝ) :
    Patch (boxNet h (cubicK κ) Ω) (inc hL) (boxK (cubicK κ) Λ) := by
  constructor
  · rintro u v ⟨a,b⟩ _ ha hb
    change a = inc hL u at ha
    change b = inc hL v at hb
    subst a b
    rfl
  · intro u v hk
    exact ⟨(inc hL u,inc hL v),⟨hk,rfl,rfl⟩,fun _ hi => Prod.ext hi.2.1 hi.2.2⟩

theorem live_axis {i : Ω × Ω} (hi : (boxNet h (cubicK κ) Ω).K i ≠ 0) :
    ∃ j, i.2.val = i.1.val + TilePressure.axis j := by
  by_contra hn
  exact hi (by change cubicK κ i.1.val i.2.val = _; simp [cubicK,hn])

theorem touch_count (κ h : ℝ) (D Ω : Finset Cubic) :
    (touch (boxNet h (cubicK κ) Ω) (D.subtype (· ∈ Ω))).card ≤ (incident D).card := by
  apply card_le_card_of_injOn (valPair Ω)
  · intro i hi
    obtain ⟨_,hk,ha⟩ := mem_filter.mp hi
    apply incident_spec.mpr
    refine ⟨?_,live_axis hk⟩
    by_contra! hn
    exact ha (mem_filter.mpr ⟨mem_univ _,mt mem_subtype.mp hn.1,mt mem_subtype.mp hn.2⟩)
  · intro i _ j _ he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))

theorem inc_range (hL : Λ ⊆ Ω) (w : Ω) : w ∈ Set.range (inc hL) ↔ w.val ∈ Λ := by
  constructor
  · rintro ⟨u,rfl⟩
    exact u.property
  · exact fun hu => ⟨⟨_,hu⟩,rfl⟩

theorem wall_count (κ h : ℝ) (hL : Λ ⊆ Ω) :
    (wall (boxNet h (cubicK κ) Ω) (inc hL)).card ≤ (incident Λ).card := by
  apply card_le_card_of_injOn (valPair Ω)
  · intro i hi
    obtain ⟨_,hk,ha⟩ := mem_filter.mp hi
    apply incident_spec.mpr
    refine ⟨?_,live_axis hk⟩
    rw [inc_range,inc_range] at ha
    by_contra! hn
    exact ha (iff_of_false hn.1 hn.2)
  · intro i _ j _ he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))

end FieldGlue.Close
#print axioms FieldGlue.Close.FAt_limit
#print axioms FieldGlue.Close.patch_inc
#print axioms FieldGlue.Close.live_axis
#print axioms FieldGlue.Close.touch_count
#print axioms FieldGlue.Close.inc_range
#print axioms FieldGlue.Close.wall_count

