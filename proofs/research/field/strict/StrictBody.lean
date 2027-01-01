import StrictDeletion
import StrictMass

/-! All vectors of Manhattan length at least three have cost strictly
greater than twice the axial mass, with an explicit uniform separation. -/
open IsingWind.Flat ShapeSymmetry BulkBridge Spin Finset Real Filter
open scoped Topology
noncomputable section
namespace DiagonalStrict
variable {p u z : ℝ} (hr : Regime p u z)
include hr

theorem all_costs (hz : z ≤ 1) (v : Cubic) :
    length₁ v * -log (step u z) ≤ (physical hr).ξ v := by
  have h (i j : Site) (hj : j ∈ cubic.adj i) : len i ≤ len j + 1 := by
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hj
    change len i ≤ len (i+a) + 1
    simp only [steps3,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [len] <;> omega
  have hh := ((physical hr).limit v).add (tendsto_const_div_atTop_nhds_zero_nat (log 2))
  rw [add_zero] at hh
  apply ge_of_tendsto hh
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let x := atSite (n • v)
  have hd := step_pos hr.interaction hr.occupied
  have ha : half u z x ≤ 2*step u z ^ len x :=
    mul_le_mul_of_nonneg_left
      (improved_decay cubic hr.interaction hr.occupied (step_tiny hr hz).1
        0 len rfl h x) (by norm_num)
  have hu := log_le_log (positive hr _) ha
  have he : len x = n * length₁ v := length_smul v n
  rw [log_mul (by norm_num) (by positivity),log_pow,he,Nat.cast_mul] at hu
  change _ ≤ -log (half u z x)/n + log 2/n
  rw [← add_div,le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)]
  linarith only [hu]

theorem mass_gap (hz : z ≤ 1) :
    2*(physical hr).ξ e₁ < 3 * -log (step u z) := by
  have hl := lead_positive hr
  have hd := step_pos hr.interaction hr.occupied
  have ht := log_lt_log (by positivity) (step_tiny hr hz).2
  rw [log_pow,log_pow] at ht
  have he := (comparison hr e₁).2
  rw [show length₁ e₁ = 1 from rfl] at he
  push_cast at *
  linarith

omit hr
variable {k h : ℝ} (hp : Regime p (bond k) (activity k h))
include hp
theorem activity_cap (hh : 0 ≤ h) : activity k h ≤ 1 := by
  have hk := hp.interaction
  rw [bond,sub_pos,one_lt_exp_iff] at hk
  exact exp_le_one_iff.mpr (by linarith)

theorem far_shell (hh : 0 ≤ h) :
    2*spinMass k h < 3 * -log (step (bond k) (activity k h)) ∧
    ∀ v : Cubic, 3 ≤ length₁ v →
      3 * -log (step (bond k) (activity k h)) ≤ (physical hp).ξ v := by
  have hz := activity_cap hp hh
  have h₁ := mass_gap hp hz
  have ht : 0 < (physical hp).ξ e₁ := axis_pos hp
  change 2*axialMass _ _ < _ ∧ _
  rw [← on_axis hp]
  refine ⟨h₁,fun v hv => le_trans ?_ (all_costs hp hz v)⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (by linarith)

theorem body (hh : 0 ≤ h) :
    (physical hp).ξ face < 2*spinMass k h ∧
    2*spinMass k h < (physical hp).ξ ![1,1,1] :=
  ⟨(strict hp hh).2,(far_shell hp hh).1.trans_le ((far_shell hp hh).2 _
    (show 3 ≤ length₁ ![1,1,1] from le_rfl))⟩

end DiagonalStrict
#print axioms DiagonalStrict.all_costs
#print axioms DiagonalStrict.mass_gap
#print axioms DiagonalStrict.far_shell
#print axioms DiagonalStrict.body
