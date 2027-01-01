import FluxTower
import MassRatio
import TransferLimit

/-!
Four genuine periodic transfer sums at sizes n and 2n. This module is
independent of the conditional diagonal-tower construction. All three
ratios are taken before passing to the bulk. Their approximation by
the leading ring weight remains an input. Convergence is proved.
-/
noncomputable section
open Filter Topology Real IsingTower IsingBand Spin IsingShort
namespace FieldTower

abbrev base := TransferBridge.base
abbrev first := TransferBridge.first
abbrev second := TransferBridge.second

variable {κ h a b P p δ : ℝ} {F : ℕ → ℝ}

def Rings (κ h a b : ℝ) (F : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Fit ((n:ℝ)^3) (base κ h n) (first κ h n)
    (second κ h n) (base κ h (2*n)) (F n) (scale a n) (scale b n)

/-- No perturbative hypothesis on the pressure conclusion. -/
theorem pressure (ha : 0 < a) (hb : b < 2*a)
    (hl : Tendsto (base κ h) atTop (𝓝 P)) (hrings : Rings κ h a b F) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      |(n:ℝ)^3 * (cubePressure n κ h - P) - 3 * F n| ≤ 4 * rate b n := by
  filter_upwards [normalized ha hb hl hrings] with n hn
  intro inst
  simpa [base, TransferBridge.base, NeZero.ne n, rate, scale] using hn.1

theorem third {S : ∀ n, Spectrum n} {cube cyl : ℕ → ℝ}
    (hr : Regime p (bond κ) (activity κ h))
    (hD : ∀ k, PhysicalData κ h k (S k) (cube k) (cyl k))
    (ha : 0 < a) (hb : b < 2*a) (hl : Tendsto (base κ h) atTop (𝓝 P))
    (hrings : Rings κ h a b F) :
    ∀ᶠ n : ℕ in atTop, |(n:ℝ)^3*(cube n-P) - 3*(S n).winding| ≤ 9*rate b n := by
  filter_upwards [normalized ha hb hl hrings,eventually_ge_atTop 3] with n hn h3
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨_,_,_,_,_,_,_,hx,_⟩ := hD n h3
  rw [← long_drop h3 hr (hD n),hx]
  simpa [base,first,TransferBridge.base,TransferBridge.first,NeZero.ne n,rate,scale] using hn.2

/-- The two-depth pressure estimator for the actual transfer, now
without a supplied spectrum, pressure remainder, or band separation. -/
theorem field_estimate (hr : Regime p (bond κ) (activity κ h))
    (ha : 0 < a) (hd : 0 < δ) (hb : spinMass κ h + δ < 2*a)
    (hl : Tendsto (base κ h) atTop (𝓝 P))
    (hrings : Rings κ h a (spinMass κ h + δ) F) :
    let m := spinMass κ h
    let Δ := min δ (gain m (log 2))
    0 < Δ ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∃ (w : Fn (Mom n)) (lam : ℝ)
      (S : Spectrum n) (D : Decomposition S (IsingTransition n κ h w)),
      (∀ x, 0 < w x) ∧ 0 < lam ∧
      (∀ x, evolve (step (Spin.square n) κ h) w x = lam*w x) ∧ Complete D ∧
      |(cylinderPressure n lam - 2 * fromDepth (IsingTransition n κ h w) D.χ / (n:ℝ)^3) - P| ≤
        32 * rate (m+Δ) n / (n:ℝ)^3 := by
  intro m Δ
  obtain ⟨S,cube,cyl,hD⟩ := physical_family hr
  have ht := third hr hD ha hb hl hrings
  obtain ⟨hd',he⟩ := depth_estimator hr hD hd (by norm_num : (0:ℝ) ≤ 9) ht
  refine ⟨hd',?_⟩
  filter_upwards [he,eventually_ge_atTop 3] with n hx hn
  intro _
  obtain ⟨w,lam,D,hw,ha,hw',hc,_,hy⟩ := hD n hn
  refine ⟨w,lam,S n,D,hw,ha,hw',hc,?_⟩
  have hh := hx w lam hw hw' D
  rw [hy] at hh
  norm_num at hh
  exact hh
def bulk (κ h : ℝ) := Classical.choose (TransferBridge.convergence κ h)

theorem converges (κ h : ℝ) : Tendsto (base κ h) atTop (𝓝 (bulk κ h)) :=
  Classical.choose_spec (TransferBridge.convergence κ h)

/-- The only finite-model input is the estimate on the three cover deficits. -/
theorem from_rings (ha : 0 < a) (hb : b < 2*a) (hrings : Rings κ h a b F) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      |(n:ℝ)^3 * (cubePressure n κ h - bulk κ h) - 3 * F n| ≤ 4 * rate b n :=
  pressure ha hb (converges κ h) hrings
end FieldTower
#print axioms FieldTower.converges
#print axioms FieldTower.from_rings
#print axioms FieldTower.pressure
#print axioms FieldTower.third
#print axioms FieldTower.field_estimate
