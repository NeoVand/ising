import MassFourier
open Filter Real Topology IsingLocal IsingBand IsingBridge
noncomputable section
namespace Spin

def fourierReal (u z : ℝ) (w : ℤ × ℤ → ℂ) (t : ℕ) : ℝ :=
  (∑' d, fourierTerm u z t w d).re

/-- The leading pole of any real-momentum transform is bounded by the
axial exponential scale. Only the error estimate at that momentum is
used. In particular the dispersion maximum is not an extra assumption. -/
theorem pole_upper {p u z x c B ε : ℝ} (hr : Regime p u z)
    (w : ℤ × ℤ → ℂ) (hw : ∀ d, ‖w d‖ ≤ 1)
    (hc : 0 < c) (hB : 0 ≤ B) (he : 0 ≤ ε)
    (hp : ∀ t, |fourierReal u z w t-c*x^t| ≤ B * exp (-(axialMass u z + ε))^t) :
    x ≤ exp (-axialMass u z) := by
  by_contra! hx
  let m := axialMass u z
  have hm : 0 < m := mass_pos hr
  have hx0 := (exp_pos _).trans hx
  have hl : -m < log x := (lt_log_iff_exp_lt hx0).mpr hx
  let a := min ((log x+m)/(2*m)) 1
  have ha : 0 < a := lt_min (div_pos (by linarith) (by positivity)) zero_lt_one
  have h1 : a ≤ 1 := min_le_right _ _
  let y := exp (-((1-a)*m))
  have hy : 0 < y := exp_pos _
  have hyx : y < x := (lt_log_iff_exp_lt hx0).mp (by
    have ht := (le_div_iff₀ (by positivity : 0 < 2*m)).mp
      (show a ≤ (log x+m)/(2*m) from min_le_left _ _)
    linarith)
  let D := ∑' d, exp (-tubeSize a * widthL d)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hy hx0).le
    ((div_lt_one hx0).mpr hyx)).const_mul (B+D)
  rw [mul_zero] at ht
  obtain ⟨t,hk⟩ := (ht.eventually (gt_mem_nhds hc)).exists
  change (B+D)*(y/x)^t < c at hk
  rw [div_pow, ← mul_div_assoc,div_lt_iff₀ (pow_pos hx0 _)] at hk
  have hw' (d) : ‖w d‖ ≤ exp (tubeSize a * widthL d) := by
    have h2 := log_pos (by norm_num : (1:ℝ) < 2)
    exact (hw d).trans (one_le_exp_iff.mpr (by unfold tubeSize widthL; positivity))
  have hf : fourierReal u z w t ≤ y^t * D := by
    have ht' := (fourier_tube hr ha h1 t w hw').2
    unfold y m D
    rw [← exp_nat_mul,mul_comm (t:ℝ)]
    exact (Complex.re_le_norm _).trans ht'
  have hbet : exp (-(axialMass u z + ε)) ≤ y := by
    change exp (-(m+ε)) ≤ _
    exact exp_le_exp.mpr (by linarith [mul_pos ha hm])
  have hh := (hp t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (exp_pos _).le hbet t) hB)
  linarith only [(abs_le.mp hh).1,hf,hk]

variable {κ h p : ℝ} {n : ℕ}

/-- A scalar comparison on the actual Gibbs field. The label of each
Fourier character is supplied here as a bounded phase multiplier.
No estimate of the leading finite eigenvalue or its weight is assumed. -/
structure BulkWindow (κ h : ℝ) (a : Control (spinMass κ h) (log 2))
    (S : Spectrum n) (q : Mom n) (x : ℝ) where
  phase : ℤ × ℤ → ℂ
  bounded : ∀ d, ‖phase d‖ ≤ 1
  k : ℕ
  c : ℝ
  weight : S.Mode → ℝ
  hk : a.γ * n ≤ (k:ℝ)
  hL : (spinMass κ h+log 2/2)*k ≤ a.c/2*n
  hc : a.a ≤ c
  hx : exp (-(spinMass κ h+log 2/2)) ≤ x
  hw : ∀ i ∈ sector S q, 0 ≤ weight i
  sum : ∑ i ∈ sector S q, weight i ≤ a.B
  pole : ∀ t, |fourierReal (bond κ) (activity κ h) phase t-c*x^t| ≤
    a.B * exp (-(spinMass κ h+log 2))^t
  compare : ∀ t ≤ k+1,
    |fourierReal (bond κ) (activity κ h) phase t - IsingLocal.moment S q weight t| ≤
      a.D * IsingBand.rate a.c n

theorem window_inner (hr : Regime p (bond κ) (activity κ h))
    {a : Control (spinMass κ h) (log 2)} {S : Spectrum n} {q : Mom n} {x : ℝ}
    (b : BulkWindow κ h a S q x) : Nonempty (a.Inner S q x) :=
  ⟨⟨b.k,fourierReal (bond κ) (activity κ h) b.phase,b.c,b.weight,b.hk,b.hL,b.hc,b.hx,
    pole_upper hr b.phase b.bounded (a.ha.trans_le b.hc) a.hB
      (log_pos (by norm_num : (1:ℝ) < 2)).le b.pole,
    b.hw,b.sum,b.pole,b.compare⟩⟩

open Asymptotics

theorem amplitude_from_correlations (hr : Regime p (bond κ) (activity κ h))
    {S : ∀ n, Spectrum n} {r : ∀ n, Mom n → ℝ} {cube cyl : ℕ → ℝ} {δ C bulk : ℝ}
    (hD : ∀ k, PhysicalData κ h k (S k) (cube k) (cyl k))
    (w : IsingLaplace.Well) (a : Control (spinMass κ h) (log 2)) (hd : 0 < δ) (hc : 0 ≤ C)
    (hi : ∀ᶠ n in atTop, ∀ q,
      (r n q = 0 ∧ Nonempty (Dark (S n) q (spinMass κ h + a.b))) ∨
        Nonempty (BulkWindow κ h a (S n) q (r n q)))
    (hq : ∀ᶠ n in atTop, |grid (r n) - image w (spinMass κ h) n| ≤
      C * rate (spinMass κ h+δ) n)
    (hthird : ∀ᶠ n : ℕ in atTop, |(n : ℝ)^3 * (cube n - bulk) - 3 * (S n).winding| ≤
      C * rate (spinMass κ h+δ) n) :
    (fun n => normalized w (spinMass κ h) cube bulk n - (1+w.c₁/n)) =O[atTop]
      (fun n : ℕ => ((n:ℝ)^2)⁻¹) := by
  refine amplitude_from_local hr hD w a hd hc ?_ hq hthird
  filter_upwards [hi] with k hk
  intro q
  rcases hk q with h' | b
  · exact Or.inl h'
  · exact Or.inr (window_inner hr (Classical.choice b))

end Spin

#print axioms Spin.pole_upper
#print axioms Spin.window_inner
#print axioms Spin.amplitude_from_correlations
