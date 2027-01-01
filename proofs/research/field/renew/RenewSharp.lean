import RenewSharpAxis
import ZeroTest

/-! The finite cube test loses only the exact area of a shell relative
to the bulk axial exponential. Thus every strictly smaller rate passes
all sufficiently large tests, including in the near-critical regime. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}

theorem shell_radius {r : ℕ} {z : Cubic} (hz : z ∈ shell r) :
    (radius z:ℝ) = (r:ℝ)+1 := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hz
  rw [cube_mem] at h₁ h₂
  exact_mod_cast (show radius z = (r:ℤ)+1 by omega)

theorem sharp_site (hk : 0 < κ) {r : ℕ} {z : Cubic} (hz : z ∈ shell r) :
    test κ r z ≤ exp (-lengthRate hk (le_refl 0) (axis 0) * ((r:ℝ)+1)) := by
  have ht := max_bound hk (le_refl 0) z
  rw [C,singleton_vanishes hk.le,zero_mul,sub_zero,shell_radius hz] at ht
  exact (le_ciSup (box_bdd 0 (cubicK κ) (pair z 0)) (cube (r+1))).trans ht

theorem sharp_area (hk : 0 < κ) (r : ℕ) :
    (∑ z ∈ shell r, test κ r z) ≤ (24*((r:ℝ)+1)^2+2) *
      exp (-lengthRate hk (le_refl 0) (axis 0) * ((r:ℝ)+1)) := by
  apply (sum_le_sum (s:=shell r) (fun _ hz => sharp_site hk hz)).trans
  rw [sum_const,nsmul_eq_mul,shell_card]
  push_cast
  exact le_rfl

theorem sharp_pass (hk : 0 < κ) (hb : b < lengthRate hk (le_refl 0) (axis 0)) :
    ∀ᶠ r : ℕ in atTop, (∑ z ∈ shell r, test κ r z) ≤ exp (-b * ((r:ℝ)+1)) := by
  have h := IsingTower.absorb (C:=26) hb 2
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h] with r hr
  apply (sharp_area hk r).trans
  simp only [IsingTower.scale,Nat.cast_add,Nat.cast_one] at hr
  apply le_trans _ hr
  exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) r]) (exp_pos _).le

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.sharp_area
#print axioms FieldParity.Local.Zero.sharp_pass
