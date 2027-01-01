import PoleJet

/-! Coefficients of the local branch of −log(1−F) are exactly the
convolution powers weighted by the reciprocal number of blocks. -/
noncomputable section
open Finset Filter Topology
namespace Pole

variable {F : ℂ → ℂ}

theorem remainder_deriv {z : ℂ} (hf : AnalyticAt ℂ F z)
    (hz : (1-F) z ∈ Complex.slitPlane) (t : ℕ) :
    HasDerivAt (fun w => -Complex.log ((1-F) w) - partialLog F t w)
      (F z ^ t * quot (1-F) z) z := by
  have hd : AnalyticAt ℂ (1-F) z := analyticAt_const.sub hf
  induction t with
  | zero =>
    simpa [partialLog,quot] using!
      (hd.differentiableAt.hasDerivAt.clog hz).neg
  | succ j ih =>
    have hj : ((j+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have he : (fun w => -Complex.log ((1-F) w) - partialLog F (j+1) w) =
        (fun w => -Complex.log ((1-F) w) - partialLog F j w) -
        (fun w => (F^(j+1)) w / ((j+1:ℕ):ℂ)) := by
      funext x
      simp [partialLog,sum_range_succ,sub_sub]
    rw [he]
    have hh := ih.sub ((hf.differentiableAt.hasDerivAt.pow (j+1)).div_const
      ((j+1:ℕ):ℂ))
    convert hh using 1
    have hs : deriv (1-F) z = -deriv F z :=
      (hf.differentiableAt.hasDerivAt.const_sub 1).deriv
    have hne : (1-F) z ≠ 0 := Complex.slitPlane_ne_zero hz
    simp only [quot,hs,Pi.sub_apply,Pi.one_apply,Nat.succ_sub_one] at hne ⊢
    field_simp
    ring

theorem log_expansion (hf : AnalyticAt ℂ F 0) (h0 : F 0 = 0) (t : ℕ) :
    coeff (1-F) t = ∑ j ∈ range t, jet (F^(j+1)) t / ((j+1:ℕ):ℂ) := by
  have hd : AnalyticAt ℂ (1-F) 0 := analyticAt_const.sub hf
  have h : (1-F) 0 = 1 := by simp [h0]
  have hc : (1-F) 0 ∈ Complex.slitPlane := h ▸ Complex.one_mem_slitPlane
  rw [← jet_partial hf]
  cases t with
  | zero => simp [coeff,partialLog,h0]
  | succ t =>
    let E : ℂ → ℂ := fun w => -Complex.log ((1-F) w) - partialLog F (t+1) w
    have he : deriv E =ᶠ[𝓝 0] F^(t+1)*quot (1-F) := by
      filter_upwards [hf.eventually_analyticAt,
        hd.continuousAt.eventually (Complex.isOpen_slitPlane.eventually_mem hc)] with z hz hw
      exact (remainder_deriv hz hw (t+1)).deriv
    have hz : jet E (t+1) = 0 := by
      rw [jet,iteratedDeriv_succ',he.iteratedDeriv_eq]
      have hx := jet_truncate hf h0 (quot_analytic hd (by simp [h])) (Nat.lt_succ_self t)
      unfold jet at hx
      rw [(div_eq_zero_iff.mp hx).resolve_right
          (by exact_mod_cast Nat.factorial_ne_zero t), zero_div]
    have hl : AnalyticAt ℂ (fun w => -Complex.log ((1-F) w)) 0 := (hd.clog hc).neg
    unfold E jet at hz
    rw [iteratedDeriv_fun_sub hl.contDiffAt (partial_analytic hf _).contDiffAt,
      sub_div] at hz
    exact sub_eq_zero.mp hz

end Pole
#print axioms Pole.remainder_deriv
#print axioms Pole.log_expansion
