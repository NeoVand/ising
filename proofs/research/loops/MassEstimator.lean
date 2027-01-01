import MassAxial
import MassRates
import Link
open Finset Filter Real Asymptotics IsingBand IsingShort IsingDiagonal
noncomputable section
namespace Spin

/-! # Estimator at the true spin-correlation mass

The finite third-rule remainder is the only asymptotic input to the
estimator. Both spectral estimates below follow from the actual weights.
No convergence of a finite-section gap to the infinite mass is used. -/

def spinMass (κ h : ℝ) := axialMass (bond κ) (activity κ h)

variable {κ h p : ℝ}
    {S : ∀ n, Spectrum n} {cube cyl : ℕ → ℝ} {δ C bulk : ℝ}

theorem bulk_spectral_bounds (hr : Regime p (bond κ) (activity κ h))
    (hD : ∀ k, PhysicalData κ h k (S k) (cube k) (cyl k)) :
    ∀ᶠ k in atTop, (S k).Gap (3*spinMass κ h/4) ∧ (S k).Sparse (spinMass κ h + log 2) := by
  obtain ⟨ha,hb⟩ := rate_window hr (bulk_threshold hr)
  filter_upwards [eventually_ge_atTop 3] with k hk
  let _ : NeZero k := ⟨by omega⟩
  obtain ⟨v,a,D,hv,_,he,_⟩ := hD k hk
  have hsep := band_of_perron hk hr hv he D
  refine ⟨?_,sparse_of_separated hsep hb⟩
  intro i hi
  refine ((S k).largest i hi).trans ?_
  change (S k).rho _ ≤ _
  exact le_trans (by linarith [(abs_le.mp (hsep.1 ((S k).mom i))).2]) ha

theorem bulk_band_approximation (hr : Regime p (bond κ) (activity κ h))
    (hD : ∀ k, PhysicalData κ h k (S k) (cube k) (cyl k)) :
    ∀ᶠ k in atTop, Bounds (S k)
      (rate (spinMass κ h + gain (spinMass κ h) (log 2)) k) := by
  have hs := bulk_spectral_bounds hr hD
  exact band_bounds (mass_pos hr) (log_pos (by norm_num))
    (div_pos (by norm_num) (log_pos (by norm_num))) ticks_upper (short_eventually hr hD)
    (hs.mono fun _ h => h.1) (hs.mono fun _ h => h.2)

theorem physical_improvement (hr : Regime p (bond κ) (activity κ h))
    (hD : ∀ k, PhysicalData κ h k (S k) (cube k) (cyl k))
    (hd : 0 < δ) (hc : 0 ≤ C)
    (hthird : ∀ᶠ k : ℕ in atTop, |(k : ℝ)^3 * (cube k - bulk) - 3 * (S k).winding| ≤
      C * rate (spinMass κ h + δ) k) :
    let m := spinMass κ h
    let Δ := min δ (gain m (log 2))
    0 < Δ ∧ ((fun k => estimate (S k) (cyl k) - bulk) =O[atTop]
      (fun k => rate (m+Δ) k / (k : ℝ)^3)) :=
  estimate_threshold hr hD (mass_pos hr) hd hc (bulk_threshold hr) hthird

theorem tower_improvement (hr : Regime p (bond κ) (activity κ h))
    (hD : ∀ k, PhysicalData κ h k (S k) (cube k) (cyl k))
    (hd : 0 < δ) (hc : 0 ≤ C)
    (ht : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∃ x : Box, ∃ e, Box.Inputs x e ∧
      x.V=(n:ℝ)^3 ∧ x.cube=cube n ∧ x.long=longPressure n κ h ∧
      x.bulk=bulk ∧ |x.diag|+15*e ≤ 2*C*rate (spinMass κ h+δ) n) :
    let m := spinMass κ h
    let Δ := min δ (gain m (log 2))
    0 < Δ ∧ ((fun k => estimate (S k) (cyl k) - bulk) =O[atTop]
      (fun k => rate (m+Δ) k / (k : ℝ)^3)) := by
  apply physical_improvement hr hD hd hc
  filter_upwards [ht,eventually_ge_atTop 3] with n g hn
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨x,e,gi,vol,cub,rect,base,bound⟩ := g
  have h := tower_remainder hn hr (hD n) gi vol cub rect
  rw [base] at h
  linarith

end Spin

#print axioms Spin.bulk_spectral_bounds
#print axioms Spin.bulk_band_approximation
#print axioms Spin.physical_improvement
#print axioms Spin.tower_improvement
