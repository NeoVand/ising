import RenewFlatSurface

/-! Telescoping the three plane entropy bounds yields a surface
enclosure with no decay or temperature restriction. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}
open FieldTower FieldGlue.Box WindingBand IsingBand
variable {a : ℝ} {t n m r : ℕ}

theorem pressure_surface (hk : 0 < κ) (hh : 0 ≤ h) (hn : 3 ≤ n) :
    0 ≤ base κ h n - FieldTower.bulk κ h ∧
    base κ h n - FieldTower.bulk κ h ≤ 3 * log 2 / n := by
  let u (j : ℕ) := 2^j*n
  let p := base κ h
  let c (i : ℕ) := 3 * log 2 / i
  have H (j : ℕ) : 0 ≤ p n - p (u j) ∧ p n - p (u j) + c (u j) ≤ c n := by
    induction j with
    | zero => simp [u]
    | succ j ih =>
      have hu : u (j+1) = 2*u j := by unfold u; rw [pow_succ',mul_assoc]
      rw [hu]
      have hj : 3 ≤ u j := hn.trans (Nat.le_mul_of_pos_left n (by positivity))
      obtain ⟨hl,he⟩ := surface_step hk hh hj
      change 0 ≤ p (u j) - p (2*u j) at hl
      have hp : 0 < (u j:ℝ) := by exact_mod_cast (show 0 < u j by omega)
      have hb : p (u j) - p (2*u j) ≤ c (2*u j) := by
        unfold c
        push_cast
        rw [le_div_iff₀ (by positivity),mul_comm]
        exact he
      have hc : c (u j) = 2*c (2*u j) := by unfold c; push_cast; ring
      exact ⟨by linarith only [ih.1,hl],by linarith only [ih.2,hb,hc]⟩
  have ht : Tendsto u atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
    exact fun j => Nat.le_mul_of_pos_right _ (by omega)
  have hl := ((converges κ h).comp ht).const_sub (p n)
  refine ⟨ge_of_tendsto hl (Eventually.of_forall fun j => (H j).1),?_⟩
  apply le_of_tendsto hl
  have hp : 0 ≤ log 2 := log_nonneg (by norm_num)
  exact Eventually.of_forall fun j => (le_add_of_nonneg_right
    (show 0 ≤ c (u j) by unfold c; positivity)).trans (H j).2

theorem pressure_unit (hk : 0 < κ) (hn : 3 ≤ n) :
    0 ≤ base κ 0 n - FieldTower.bulk κ 0 ∧ base κ 0 n - FieldTower.bulk κ 0 ≤ 1 := by
  obtain ⟨hl,hb⟩ := pressure_surface hk (le_refl 0) hn
  have hp : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  refine ⟨hl,hb.trans ((div_le_one (by linarith : 0 < (n:ℝ))).mpr ?_)⟩
  linarith only [hp,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.pressure_surface
#print axioms FieldParity.Local.Zero.pressure_unit
