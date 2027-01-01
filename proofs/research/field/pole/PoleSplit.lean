import PoleCore
/-! A simple zero produces the exact unit term. The removable part is
the negative logarithmic derivative of the divided difference. -/
noncomputable section
open Filter Metric Topology
namespace Pole

variable {D : ℂ → ℂ} {r z : ℂ} {R C : ℝ}

theorem slope_analytic (hr : AnalyticAt ℂ D r) (hz : AnalyticAt ℂ D z) :
    AnalyticAt ℂ (dslope D r) z := by
  let U := {x | AnalyticAt ℂ D x}
  have hu : U ∈ 𝓝 r := hr.eventually_analyticAt
  have hv : U ∈ 𝓝 z := hz.eventually_analyticAt
  have hd : DifferentiableOn ℂ D U := fun x hx =>
    (show AnalyticAt ℂ D x from hx).differentiableAt.differentiableWithinAt
  exact ((Complex.differentiableOn_dslope hu).mpr hd).analyticAt hv

theorem split_exact (hd : AnalyticAt ℂ D r) (hr : D r = 0)
    (hz : AnalyticAt ℂ D z) (hne : D z ≠ 0) :
    quot (dslope D r) z = quot D z - kernel r z := by
  have he : D = (fun x => x-r) * dslope D r := by
    funext x
    simpa [smul_eq_mul,hr] using (sub_smul_dslope D r x).symm
  have hp := ((hasDerivAt_id' z).sub_const r).mul
    (slope_analytic hd hz).differentiableAt.hasDerivAt
  rw [← he] at hp
  have hzr : z-r ≠ 0 := sub_ne_zero.mpr (by rintro rfl; contradiction)
  have he' : D z = (z-r)*dslope D r z := congrFun he z
  have hq : dslope D r z ≠ 0 := right_ne_zero_of_mul (he' ▸ hne)
  rw [quot,quot,kernel,hp.deriv,he',show r-z = -(z-r) by ring]
  simp only [inv_neg]
  field_simp
  ring

theorem off_grid (hR : 0 < R) (hD : AnalyticOnNhd ℂ D (closedBall 0 R))
    (h : D 0 = 1) (hz : ∀ z ∈ closedBall (0:ℂ) R, D z ≠ 0)
    (hC : ∀ z ∈ sphere (0:ℂ) R, ‖quot D z‖ ≤ C) (k : ℕ) :
    ‖((k+1:ℕ):ℂ)*coeff D (k+1)‖ ≤ C / R^k := by
  rw [coeff_quot (hD _ (mem_closedBall_self hR.le)) h]
  exact raw_bound hR (fun z h => quot_analytic (hD z h) (hz z h)) hC k

theorem on_grid (hR : 0 < R) (hD : AnalyticOnNhd ℂ D (closedBall 0 R))
    (h : D 0 = 1) (hr : r ∈ ball (0:ℂ) R) (hz : D r = 0)
    (hs : deriv D r ≠ 0) (hu : ∀ z ∈ closedBall (0:ℂ) R, D z = 0 → z = r)
    (hC : ∀ z ∈ sphere (0:ℂ) R, ‖quot D z - kernel r z‖ ≤ C) (k : ℕ) :
    ‖((k+1:ℕ):ℂ)*coeff D (k+1) - r⁻¹^(k+1)‖ ≤ C / R^k := by
  have hr' := hD r (ball_subset_closedBall hr)
  have ha : AnalyticOnNhd ℂ (quot (dslope D r)) (closedBall 0 R) := by
    intro z hzb
    refine quot_analytic (slope_analytic hr' (hD z hzb)) ?_
    by_cases hzr : z = r
    · rw [hzr,dslope_same]
      exact hs
    · rw [dslope_of_ne _ hzr,slope_def_field,hz,sub_zero]
      exact div_ne_zero (fun h => hzr (hu z hzb h)) (sub_ne_zero.mpr hzr)
  have hh : ∀ z ∈ sphere (0:ℂ) R, ‖quot (dslope D r) z‖ ≤ C := by
    intro z hzb
    have hc := sphere_subset_closedBall hzb
    have hn : D z ≠ 0 := by
      intro hx
      have hl : dist z 0 < R := by rw [hu z hc hx]; exact hr
      exact hl.ne (mem_sphere.mp hzb)
    rw [split_exact hr' hz (hD z hc) hn]
    exact hC z hzb
  have h0 : AnalyticAt ℂ D 0 := hD 0 (mem_closedBall_self hR.le)
  have h0' : D 0 ≠ 0 := by simp [h]
  have h0r : (0:ℂ) ≠ r := by rintro rfl; contradiction
  have eq : quot (dslope D r) =ᶠ[𝓝 0] fun z => quot D z - kernel r z := by
    filter_upwards [h0.eventually_analyticAt, h0.continuousAt.eventually_ne h0']
      with z ha' hh' using split_exact hr' hz ha' hh'
  have hk : AnalyticAt ℂ (kernel r) 0 :=
    (analyticAt_const.sub analyticAt_id).inv (sub_ne_zero.mpr h0r.symm)
  have hbound := raw_bound hR ha hh k
  rw [eq.iteratedDeriv_eq,iteratedDeriv_fun_sub (quot_analytic h0 h0').contDiffAt
      hk.contDiffAt,kernel_iter r k 0 h0r,sub_zero,sub_div,
      mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero k :
        (k.factorial:ℂ) ≠ 0)] at hbound
  rw [coeff_quot h0 h]
  exact hbound

end Pole
#print axioms Pole.slope_analytic
#print axioms Pole.split_exact
#print axioms Pole.off_grid
#print axioms Pole.on_grid
