import SpinClock
import Diagonal

/-! The rectangular pressure uses twice as many applications of exactly
the same physical transfer as the cubic pressure. Join the winding tower
to the estimator with this identity. -/
open Finset IsingBand IsingDiagonal Spin Real Filter Asymptotics
noncomputable section
namespace IsingShort

variable {κ h p : ℝ}

def longPressure (n : ℕ) [NeZero n] (κ h : ℝ) :=
  log (periodicZ (step (square n) κ h) (2*n)) / (2*(n:ℝ)^3)

theorem long_drop {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hr : Regime p (bond κ) (activity κ h)) {cube cyl : ℝ} {S : Spectrum n}
    (hD : PhysicalData κ h n S cube cyl) :
    (n:ℝ)^3*(cube-longPressure n κ h) = S.winding := by
  obtain ⟨v,lam,V,hv,hl,he,hc,ha,_⟩ := hD hn
  obtain ⟨μ,H⟩ := ising_form hn hr hv he
  have hz : 0 < 1 + S.trace (2*n) := by linarith [S.trace_nonneg (2*n)]
  have hh : 0 < (n:ℝ) := by positivity
  have ht : 2*(n:ℝ)^3 * (longPressure n κ h - cylinderPressure n lam)
      = log (1+S.trace (2*n)) := by
    rw [longPressure,cylinderPressure,periodic_trace H hv he hl hc,Real.log_mul
      (pow_pos hl _).ne' hz.ne', Real.log_pow]
    push_cast
    field_simp
    ring
  rw [ha,Spectrum.winding]
  linarith [pressure_trace hn hr hv hl he hc]

theorem tower_remainder {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hr : Regime p (bond κ) (activity κ h)) {cube cyl : ℝ} {S : Spectrum n}
    (hD : PhysicalData κ h n S cube cyl) {x : Box} {e : ℝ}
    (g : Box.Inputs x e) (vol : x.V=(n:ℝ)^3)
    (cub : x.cube=cube) (rect : x.long=longPressure n κ h) :
    |(n:ℝ)^3*(cube-x.bulk)-3*S.winding| ≤ (|x.diag|+15*e)/2 := by
  rw [← long_drop hn hr hD,← rect,← cub,← vol]
  obtain ⟨a,b⟩ := abs_le.mp (Box.tower g)
  have ht := Box.first_diagonal g
  unfold Box.hat at ht
  obtain ⟨c,d⟩ := abs_le.mp ht
  rw [abs_le]
  constructor <;> linarith [le_abs_self x.diag, neg_le_abs x.diag]

theorem from_tower (hr : Regime p (bond κ) (activity κ h))
    {S : ∀ n, Spectrum n} {m δ C bulk : ℝ} {cube cyl : ℕ → ℝ}
    (hD : ∀ k, PhysicalData κ h k (S k) (cube k) (cyl k))
    (hm : 0 < m) (hd : 0 < δ) (hc : 0 ≤ C)
    (hgap : ∀ d : ℝ, 0 < d → ∀ᶠ k in atTop, (S k).Gap (m-d))
    (ht : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∃ x : Box, ∃ e, Box.Inputs x e ∧
      x.V=(n:ℝ)^3 ∧ x.cube=cube n ∧ x.long=longPressure n κ h ∧
      x.bulk=bulk ∧ |x.diag|+15*e ≤ 2*C*rate (m+δ) n) :
    ∃ Δ : ℝ, 0 < Δ ∧ ((fun k => estimate (S k) (cyl k) - bulk) =O[atTop]
      (fun k => rate (m+Δ) k / (k : ℝ)^3)) := by
  apply estimator_from_bulk hr hD hm hd hc hgap
  filter_upwards [ht,eventually_ge_atTop 3] with n g hn
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨x,e,gi,vol,cub,rect,base,bound⟩ := g
  have h := tower_remainder hn hr (hD n) gi vol cub rect
  rw [base] at h
  linarith

end IsingShort
#print axioms IsingShort.long_drop
#print axioms IsingShort.tower_remainder
#print axioms IsingShort.from_tower

