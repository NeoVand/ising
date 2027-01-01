import SpinClock
open Finset IsingBand IsingShort Real Filter Asymptotics
noncomputable section
namespace Spin

/-! # An explicit threshold for retaining exponential accuracy

The estimator does not need convergence of the cylinder mass. A
one-sided lower bound on the bulk correlation scale suffices. -/

variable {p u z κ h m : ℝ}

theorem rate_window (hr : Regime p u z) (hm : lead p u z / 2 ≤ exp (-m)) :
    lead p u z + 2*err p u z ≤ exp (-(3*m/4)) ∧
      4*err p u z ≤ exp (-(m+log 2)) := by
  let L := lead p u z
  let E := err p u z
  have hs : 18*E < L := hr.strict
  have he : 0 ≤ E := by unfold E err; positivity
  have hl : 0 < L := by linarith
  have ht : L + E < 1/16 := (rate_small hr).2
  change L/2 ≤ exp (-m) at hm
  constructor
  · change L + 2*E ≤ _
    have hh : (L+2*E)^4 ≤ exp (-(3*m/4))^4 := by
      calc
        _ ≤ (10/9*L)^4 := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ (L/2)^3 := by
          linarith only [mul_le_mul_of_nonneg_right (show L ≤ 1/16 by linarith)
            (show (0:ℝ) ≤ L^3 by positivity),show (0:ℝ) ≤ L^3 by positivity]
        _ ≤ exp (-m)^3 := pow_le_pow_left₀ (by positivity) hm _
        _ = _ := by rw [← exp_nat_mul, ← exp_nat_mul]; push_cast; congr 1; ring
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) hh
  · change 4*E ≤ _
    rw [neg_add, exp_add, exp_neg (log 2), exp_log (by norm_num)]
    linarith

theorem estimate_threshold (hr : Regime p (bond κ) (activity κ h))
    {S : ∀ n, Spectrum n} {δ C bulk : ℝ} {cube cyl : ℕ → ℝ}
    (hD : ∀ k, PhysicalData κ h k (S k) (cube k) (cyl k))
    (hm : 0 < m) (hd : 0 < δ) (hc : 0 ≤ C)
    (hscale : lead p (bond κ) (activity κ h) / 2 ≤ exp (-m))
    (hthird : ∀ᶠ k : ℕ in atTop, |(k : ℝ)^3 * (cube k - bulk) - 3 * (S k).winding| ≤
      C * rate (m+δ) k) :
    0 < min δ (gain m (log 2)) ∧
    ((fun k => estimate (S k) (cyl k) - bulk) =O[atTop]
      (fun k => rate (m + min δ (gain m (log 2))) k / (k : ℝ)^3)) := by
  obtain ⟨hG,hR⟩ := rate_window hr hscale
  have hb : ∀ᶠ k in atTop, Separated (S k) (lead p (bond κ) (activity κ h))
      (err p (bond κ) (activity κ h)) := by
    filter_upwards [eventually_ge_atTop 3] with k hk
    let _ : NeZero k := ⟨by omega⟩
    obtain ⟨v,a,D,hv,_,he,_⟩ := hD k hk
    exact band_of_perron hk hr hv he D
  refine band_estimator hm (log_pos (by norm_num)) (div_pos (by norm_num) (log_pos (by norm_num)))
    hd hc ticks_upper (short_eventually hr hD) ?_
    (hb.mono (fun _ hh => sparse_of_separated hh hR)) ?_ hthird
  · filter_upwards [hb] with k hk
    intro i hi
    refine ((S k).largest i hi).trans ?_
    change (S k).rho _ ≤ _
    exact le_trans (by linarith [(abs_le.mp (hk.1 ((S k).mom i))).2]) hG
  · filter_upwards [eventually_ge_atTop 3] with k hk
    let _ : NeZero k := ⟨by omega⟩
    obtain ⟨v,a,D,hv,ha,he,hc,hu,hw⟩ := hD k hk
    rw [hu,hw]
    exact pressure_trace hk hr hv ha he hc

end Spin

#print axioms Spin.rate_window
#print axioms Spin.estimate_threshold
