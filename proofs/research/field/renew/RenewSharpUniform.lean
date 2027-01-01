import RenewSharpLimit
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! One finite cube approximates the full zero-field axial mass curve
uniformly in positive coupling. A consequence is continuity on the
entire positive half-line, including any vanishing-mass boundary. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}

theorem shell_width_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, shellWidth r < ε := by
  have h := IsingTower.absorb (C:=26) (a:=0) (half_pos hε) 2
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h] with r hr
  simp only [IsingTower.scale,Nat.cast_add,Nat.cast_one,neg_zero,zero_mul,exp_zero] at hr
  have hu : 24*((r:ℝ)+1)^2 + 2 ≤ 26*((r:ℝ)+1)^2 := by
    nlinarith [Nat.cast_nonneg (α:=ℝ) r]
  have ht := log_le_log (by positivity) hr
  rw [log_mul (by positivity) (by positivity),log_exp,log_one] at ht
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [shellWidth,div_le_iff₀ (by positivity)]
  exact (log_le_log (by positivity) hu).trans (by linarith)

def axisMass (k : Set.Ioi (0:ℝ)) := lengthRate k.property (le_refl 0) (axis 0)

theorem sharp_uniform :
    TendstoUniformly (fun r (k : Set.Ioi (0:ℝ)) => shellEstimate k.val r) axisMass atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [shell_width_small hε] with r hr
  intro k
  obtain ⟨hl,hu⟩ := shell_interval k.property r
  rw [Real.dist_eq,axisMass,abs_of_nonneg (sub_nonneg.mpr hl)]
  exact lt_of_le_of_lt (sub_le_iff_le_add'.mpr hu) hr

theorem continuous_box_weight (Λ : Finset Cubic) (s : Spin Λ) :
    Continuous (fun t : ℝ => (boxNet 0 (cubicK t) Λ).weight s) := by
  simp only [Graph.weight_exp,boxNet,net,boxK]
  apply Continuous.rexp
  apply Continuous.add continuous_const
  refine continuous_finsetSum _ fun i _ => ?_
  have hk : Continuous (fun t => cubicK t i.1.val i.2.val) := by
    unfold cubicK
    by_cases h : ∃ j, i.2.val = i.1.val + axis j
    · simp [h]
      exact continuous_id
    simp [h]
    exact continuous_const
  exact (hk.mul continuous_const).mul continuous_const

theorem continuous_test (z : Cubic) (r : ℕ) :
    Continuous (fun t => test t r z) := by
  let Λ := cube (r+1)
  have hZ : Continuous (fun t => (boxNet 0 (cubicK t) Λ).Z) :=
    continuous_finsetSum _ fun s _ => continuous_box_weight Λ s
  unfold test momentAt
  by_cases h : pair z 0 ⊆ cube (r+1)
  · simp only [ite_eq_left h,avg]
    exact (continuous_finsetSum _ fun s _ =>
      (continuous_box_weight Λ s).mul continuous_const).div hZ (fun t =>
        (boxNet 0 (cubicK t) Λ).Z_pos.ne')
  simp [h]
  exact continuous_const

theorem continuous_shell (r : ℕ) :
    Continuous (fun k : Set.Ioi (0:ℝ) => shellEstimate k.val r) := by
  have hs : Continuous (fun k : Set.Ioi (0:ℝ) => ∑ z ∈ shell r, test k.val r z) :=
    continuous_finsetSum _ fun z _ => (continuous_test z r).comp continuous_subtype_val
  exact (hs.log fun k => (shell_positive k.property r).ne').neg.div_const _

theorem axisMass_continuous : Continuous axisMass :=
  sharp_uniform.continuous (Eventually.of_forall continuous_shell).frequently

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.sharp_uniform
#print axioms FieldParity.Local.Zero.axisMass_continuous
