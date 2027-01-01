import ZeroIterate
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

theorem budget_strict (R : ℕ) : 0 < budget R :=
  div_pos (by unfold bound; positivity) (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num)))

/-- Reserve half the moment estimate for the field and half for pairs. -/
theorem scales (R : ℕ) : ∃ (n : ℕ) (a : ℝ), 0 < a ∧
    budget R * exp (-(n:ℝ)) ≤ a^2/2 ∧ (bound (n*R+1) : ℝ)^4 * a^2 ≤ exp (-1) := by
  have hs := IsingTower.absorb (a:=1/2) (b:=1) (C:=(2*(R:ℝ)+3)^12 * (2*budget R))
    (by norm_num) 12
  obtain ⟨n,hn,h₂⟩ := (hs.and (eventually_ge_atTop (2:ℕ))).exists
  have hb := budget_strict R
  refine ⟨n,√(2*budget R*exp (-(n:ℝ))),by positivity,?_,?_⟩
  · rw [sq_sqrt (by positivity)]
    exact le_of_eq (by ring)
  rw [sq_sqrt (by positivity)]
  have hu : (2:ℝ) ≤ n := by exact_mod_cast h₂
  have he : (bound (n*R+1):ℝ)^4 ≤ (2*(R:ℝ)+3)^12 * (n:ℝ)^12 := by
    unfold bound
    push_cast
    rw [←pow_mul,←mul_pow]
    apply pow_le_pow_left₀ (by positivity) _ (3*4)
    nlinarith
  unfold IsingTower.scale at hn
  rw [neg_one_mul] at hn
  apply le_trans (mul_le_mul_of_nonneg_right he (by positivity))
  apply le_trans _ (hn.trans (exp_le_exp.mpr (by linarith)))
  exact le_of_eq (by ring)

theorem interval (R : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 ≤ h → h < d → budget R * tanh h ≤ a/2 := by
  have hc : Continuous (fun h : ℝ => budget R * tanh h) := by
    simp only [tanh_eq_sinh_div_cosh]
    exact continuous_const.mul (continuous_sinh.div continuous_cosh (fun y => (cosh_pos y).ne'))
  have ht : ∀ᶠ h : ℝ in 𝓝 0, budget R * tanh h < a/2 :=
    hc.continuousAt.eventually (gt_mem_nhds (by simp; positivity))
  obtain ⟨d,hd,ht⟩ := Metric.eventually_nhds_iff.mp ht
  exact ⟨d,hd,fun h hp hh => (ht (by rwa [Real.dist_eq,sub_zero,abs_of_nonneg hp])).le⟩

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.budget_strict
#print axioms FieldParity.Local.Zero.scales
#print axioms FieldParity.Local.Zero.interval
