import CloseContinuity

/-! Pass a directional pressure-gain estimate to the boundary field
without an assumption of continuity of the inverse length there. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical

theorem pressure_zero_increment {κ b : ℝ} (hk : 0 < κ) (hb : 0 ≤ b) (x : Cubic)
    (h : ∀ a : ℝ, ∀ ha : 0 < a, ∀ _hab : a ≤ b,
      lengthRate hk ha.le x + ((taxicab x).toNat:ℝ) * 2 *
        (FieldTower.bulk κ b - FieldTower.bulk κ a) ≤ lengthRate hk hb x) :
    lengthRate hk (le_refl 0) x + ((taxicab x).toNat:ℝ) * 2 *
      (FieldTower.bulk κ b - FieldTower.bulk κ 0) ≤ lengthRate hk hb x := by
  rcases hb.eq_or_lt with he|hp
  · subst b
    simp
  have hT : Tendsto (FieldTower.bulk κ) (𝓝[>] (0:ℝ)) (𝓝 (FieldTower.bulk κ 0)) :=
    (bulk_field_continuous κ).continuousAt.continuousWithinAt
  apply le_of_tendsto (((hT.const_sub (FieldTower.bulk κ b)).const_mul
    (((taxicab x).toNat:ℝ)*2)).const_add (lengthRate hk (le_refl 0) x))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with a ha hab
  have ha' : 0 < a := ha
  have hab' : a < b := hab
  apply le_trans _ (h a ha' hab'.le)
  apply add_le_add_left
  have hm := field_increment hk le_rfl ha'.le x
  rw [cosh_zero,div_one] at hm
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity)
    (log_nonneg (one_le_cosh a)))).trans hm

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.pressure_zero_increment
