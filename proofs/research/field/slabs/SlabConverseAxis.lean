import SlabConverse
import RenewSharpAxis

/-! The susceptibility is finite exactly when one axial directional rate is strictly positive. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ : ℝ}

theorem axis_all (hk : 0 < κ) (x : Cubic) :
    two κ 0 x ≤ exp (-lengthRate hk (le_refl 0) (axis 0) * (radius x:ℝ)) := by
  have hh := max_bound hk le_rfl x
  rw [C,singleton_vanishes hk.le,zero_mul,sub_zero] at hh
  exact hh

theorem finite_iff_axial (hk : 0 < κ) :
    Summable (two κ 0) ↔ 0 < lengthRate hk (le_refl 0) (axis 0) := by
  constructor
  · intro hs
    obtain ⟨r,hf⟩ := (criterion hk.le).mp hs
    apply test_strict hk hf
    intro he
    have := congrFun he 0
    simp [axis] at this
  intro ha
  exact radial_summable (K:=1) ha (two_nonneg hk.le le_rfl) (fun x => by
    rw [one_mul]
    exact axis_all hk x)

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.axis_all
#print axioms FieldParity.Local.Zero.finite_iff_axial

