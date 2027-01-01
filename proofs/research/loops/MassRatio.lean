import MassResponse
open Finset IsingBand Real
noncomputable section
namespace Spin

/-! # Recover the full band trace from two depths of the response

Taking times n and 2n cancels the unknown residue exactly in the main
term. Absolute errors are on the omitted spectral scale. -/

theorem two_depth {F : ℕ → ℝ} {c β r : ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hr : 0 < r) (hb : 0 ≤ β) (hbr : 4*β ≤ r) (hc : 1/3 ≤ c)
    (h : ∀ k : ℕ, |F k - c*r^k| ≤ β^k) :
    r^n/4 ≤ F n ∧ |F (2*n) / F n - r^n| ≤ 8*β^n := by
  have hp := pow_pos hr n
  have hu : (4:ℝ)^2 ≤ (4:ℝ)^n := pow_le_pow_right₀ (by norm_num) hn
  have he : (4:ℝ)^2 * β^n ≤ r^n := by
    refine (mul_le_mul_of_nonneg_right hu (pow_nonneg hb n)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hbr _
  have h1 := abs_le.mp (h n)
  have hl : r^n/4 ≤ F n := by linarith [mul_le_mul_of_nonneg_right hc hp.le]
  have h0 : 0 < F n := by linarith
  refine ⟨hl,?_⟩
  rw [div_sub' h0.ne',abs_div,abs_of_pos h0,div_le_iff₀ h0]
  have h2 := abs_le.mp (h (2*n))
  rw [two_mul,pow_add,pow_add] at h2
  have ht : β^n * β^n ≤ r^n * β^n :=
    mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hb n]) (pow_nonneg hb n)
  rw [abs_le,two_mul]
  constructor <;> linarith only [h2.1,h2.2,ht,mul_le_mul_of_nonneg_right h1.1 hp.le,
    mul_le_mul_of_nonneg_right h1.2 hp.le,mul_le_mul_of_nonneg_right hl (pow_nonneg hb n)]

variable {n : ℕ} [NeZero n] {κ h p : ℝ}

def fromDepth (A : Space (Mom n) →ₗ[ℂ] Space (Mom n))
    (χ : Mom n → Mom n → ℂ) :=
  ∑ q, response A (χ q) (2*n) / response A (χ q) n

theorem response_band (hn : 3 ≤ n) (hr : Regime p (bond κ) (activity κ h))
    {w : Fn (Mom n)} {lam : ℝ} (hw : ∀ x, 0 < w x)
    (he : ∀ x, evolve (step (square n) κ h) w x = lam*w x)
    {S : Spectrum n} (D : Decomposition S (IsingTransition n κ h w)) :
    |fromDepth (IsingTransition n κ h w) D.χ - S.band n| ≤
      (n:ℝ)^2 * (8*(4*err p (bond κ) (activity κ h))^n) := by
  let E := err p (bond κ) (activity κ h)
  have hs := band_of_perron hn hr hw he D
  have hb : 0 ≤ E := by unfold E err; positivity
  rw [fromDepth,Spectrum.band,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have tr : (n:ℝ)^2 * (8*(4*E)^n) = ∑ _ : Mom n, 8*(4*E)^n := by simp [Mom,sq]
  rw [tr]
  refine sum_le_sum fun q _ => ?_
  obtain ⟨c,hc,_,ht⟩ := visible_response hn hr hw he D q
  have hg : 4*(4*E) < S.rho q := by
    unfold E
    linarith [hr.strict,(abs_le.mp (hs.1 q)).1]
  exact (two_depth (n := n) (by omega) (by linarith) (by positivity) hg.le hc ht).2

theorem response_rate (hn : 3 ≤ n) (hr : Regime p (bond κ) (activity κ h))
    {w : Fn (Mom n)} {lam : ℝ} (hw : ∀ x, 0 < w x)
    (he : ∀ x, evolve (step (square n) κ h) w x = lam*w x)
    {S : Spectrum n} (D : Decomposition S (IsingTransition n κ h w))
    (hs : (n:ℝ)^3 ≤ exp (log 2/4*n)) :
    |fromDepth (IsingTransition n κ h w) D.χ - S.band n| ≤
      8 * rate (spinMass κ h + log 2/2) n := by
  have hb := (rate_window hr (bulk_threshold hr)).2
  apply (response_band hn hr hw he D).trans
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  calc
    _ ≤ exp (log 2/4*n) * (8 * exp (-(spinMass κ h+log 2)) ^ n) := by
        have h1 := (pow_le_pow_right₀ hn' (by decide : 2 ≤ 3)).trans hs
        refine mul_le_mul h1 ?_ (by unfold err; positivity) (exp_pos _).le
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold err;positivity) hb n)
          (by norm_num)
    _ ≤ _ := by
        rw [← exp_nat_mul,mul_left_comm,← exp_add]
        have h1 := mul_nonneg (log_pos (by norm_num : (1:ℝ) < 2)).le (Nat.cast_nonneg n : (0:ℝ) ≤ n)
        unfold rate
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)


open Filter

theorem depth_estimator {S : ∀ n, Spectrum n} {cube cyl : ℕ → ℝ} {δ C bulk : ℝ}
    (hr : Regime p (bond κ) (activity κ h))
    (hD : ∀ k, PhysicalData κ h k (S k) (cube k) (cyl k))
    (hd : 0 < δ) (hc : 0 ≤ C)
    (hthird : ∀ᶠ k : ℕ in atTop, |(k : ℝ)^3 * (cube k - bulk) - 3 * (S k).winding| ≤
      C * rate (spinMass κ h + δ) k) :
    let m := spinMass κ h
    let Δ := min δ (gain m (log 2))
    0 < Δ ∧ ∀ᶠ k : ℕ in atTop, ∀ [NeZero k] (w : Fn (Mom k)) (lam : ℝ),
      (∀ x, 0 < w x) →
      (∀ x, evolve (step (square k) κ h) w x = lam*w x) →
      ∀ D : Decomposition (S k) (IsingTransition k κ h w),
      |(cyl k - 2 * fromDepth (IsingTransition k κ h w) D.χ / (k:ℝ)^3) - bulk| ≤
        (C + 23) * rate (m+Δ) k / (k:ℝ)^3 := by
  intro m Δ
  refine ⟨lt_min hd (gain_pos (mass_pos hr) (log_pos (by norm_num))),?_⟩
  filter_upwards [eventually_ge_atTop 3,bulk_band_approximation hr hD,
    cube_cost (log_pos (by norm_num : (1:ℝ) < 2)), hthird] with k hk hb hs ht
  intro _ w lam hw he D
  have hp : 0 < (k:ℝ)^3 := by positivity
  have hu : (k : ℝ)^3 * (cube k - cyl k) = log (1 + (S k).trace k) := by
    obtain ⟨v,a,V,hv,ha,he',hc',hx,hy⟩ := hD k hk
    rw [hx,hy]
    exact pressure_trace hk hr hv ha he' hc'
  have h1 := pressure_bound (by omega) hb hu ht
  have h2 := response_rate hk hr hw he D hs
  have h3 := rate_anti (add_le_add_right (show Δ ≤ gain m (log 2) from min_le_right _ _) m) k
  have h4 := rate_anti (add_le_add_right (show gain m (log 2) ≤ log 2/2 from min_le_right _ _) m) k
  have h5 := mul_le_mul_of_nonneg_left
    (rate_anti (add_le_add_right (show Δ ≤ δ from min_le_left _ _) m) k) hc
  rw [le_div_iff₀ hp,← abs_of_pos hp,← abs_mul] at h1 ⊢
  rw [abs_of_pos hp]
  unfold estimate at h1
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne'] at h1 ⊢
  unfold m at *
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h1,abs_le.mp h2,h3,h4,h5]

/-- No bulk remainder hypothesis or supplied spectral data. -/
theorem finite_response_pressure (hr : Regime p (bond κ) (activity κ h)) :
    let m := spinMass κ h
    ∀ᶠ k : ℕ in atTop, ∀ [NeZero k], ∃ (w : Fn (Mom k)) (lam : ℝ)
      (S : Spectrum k) (D : Decomposition S (IsingTransition k κ h w)),
      (∀ x, 0 < w x) ∧ 0 < lam ∧
      (∀ x, evolve (step (square k) κ h) w x = lam*w x) ∧ Complete D ∧
      |(k:ℝ)^3 * (cubePressure k κ h - cylinderPressure k lam) -
        fromDepth (IsingTransition k κ h w) D.χ| ≤ 9 * rate (m + gain m (log 2)) k := by
  intro m
  obtain ⟨S,cube,cyl,hD⟩ := physical_family hr
  filter_upwards [eventually_ge_atTop 3,bulk_band_approximation hr hD,
    cube_cost (log_pos (by norm_num : (1:ℝ) < 2))] with k hk hb hs
  intro _
  obtain ⟨w,a,D,hw,ha,he,hc,_⟩ := hD k hk
  refine ⟨w,a,S k,D,hw,ha,he,hc,?_⟩
  rw [pressure_trace hk hr hw ha he hc]
  have h2 := response_rate hk hr hw he D hs
  have h4 := rate_anti (add_le_add_right (show gain m (log 2) ≤ log 2/2 from min_le_right _ _) m) k
  unfold m at *
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hb.log,abs_le.mp h2,h4]

end Spin

#print axioms Spin.two_depth
#print axioms Spin.response_band
#print axioms Spin.response_rate
#print axioms Spin.depth_estimator
#print axioms Spin.finite_response_pressure
