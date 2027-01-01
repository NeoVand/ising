import SpinEnds
import Clock
open Finset IsingBand IsingShort Real
noncomputable section
namespace Spin

/-! # Endpoint increments and the short centered trace -/

variable {T : Type} [Fintype T] [DecidableEq T]
variable {κ h p : ℝ}

theorem strip_gauge (P : Plane T) (hd : ∀ i, #(P.adj i) = 4) (t : ℕ)
    (x y : Finset T) :
    strip (step P κ h) t x y = baseline T κ h ^ t * (diag κ x / diag κ y) *
      strip (matrix P (bond κ) (activity κ h)) t x y := by
  induction t generalizing x with
  | zero =>
    have hp : 0 < diag κ y := exp_pos _
    by_cases h : x = y <;> simp [strip,h,hp.ne']
  | succ k ih =>
    rw [strip,strip,mul_sum,pow_succ]
    refine sum_congr rfl fun z _ => ?_
    rw [ih, step_eq P hd]
    have hp : 0 < diag κ z := exp_pos _
    have hy : 0 < diag κ y := exp_pos _
    field_simp

theorem increment_bound (P : Plane T) (hd : ∀ i, #(P.adj i) = 4)
    (hr : Regime p (bond κ) (activity κ h)) {t : ℕ} (ht : 3 ≤ t)
    (x y : Finset T) (i : T) (hi : i ∉ y) :
    |increment (step P κ h) t x y i - increment (step P κ h) t ∅ y i| ≤
      4*bond κ*(1/2:ℝ)^(t-2) := by
  obtain ⟨k,rfl⟩ : ∃ k, t = k+3 := ⟨t-3,by omega⟩
  let W := matrix P (bond κ) (activity κ h)
  have hp := strip_positive (matrix_pos P hr.interaction.le hr.occupied) (k+2)
  have hb : 0 < baseline T κ h ^ (k+3) := pow_pos (exp_pos _) _
  have hdg (X : Finset T) : 0 < diag κ X := exp_pos _
  have hl (X Y) : log (strip (step P κ h) (k+3) X Y) =
      log (baseline T κ h ^ (k+3)) + (log (diag κ X) - log (diag κ Y)) +
      log (strip W (k+3) X Y) := by
    rw [strip_gauge P hd,log_mul (mul_pos hb (div_pos (hdg X) (hdg Y))).ne' (hp _ _).ne',
      log_mul hb.ne' (div_pos (hdg X) (hdg Y)).ne',log_div (hdg X).ne' (hdg Y).ne']
  unfold increment
  simp_rw [hl]
  rw [show k + 3 - 2 = k + 1 by omega]
  refine le_trans (le_of_eq (congrArg abs ?_)) (pin_slab P hr k x y i hi)
  unfold W
  ring

theorem short_trace {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hr : Regime p (bond κ) (activity κ h))
    {S : Spectrum n} {cube cyl : ℝ} (hD : PhysicalData κ h n S cube cyl)
    {t : ℕ} (ht : 3 ≤ t)
    (hs : 2 * (n:ℝ)^2 * (4*bond κ*(1/2:ℝ)^(t-2)) ≤ log 2) :
    S.trace t ≤ 1 := by
  obtain ⟨v,lam,V,hv,hl,he,hc,_⟩ := hD hn
  obtain ⟨μ,H⟩ := ising_form hn hr hv he
  have hu := hr.interaction
  obtain ⟨k,rfl⟩ : ∃ k, t = k+1 := ⟨t-1,by omega⟩
  have small' : 2 * (Fintype.card (Mom n):ℝ) * (4*bond κ*(1/2:ℝ)^((k+1)-2)) ≤ log 2 := by
    simpa [Mom,sq] using hs
  have z := IsingShort.short he hl hv (fun _ _ => exp_pos _) k (by positivity) small'
    (increment_bound (square n) (square_degree n hn) hr ht)
  rw [periodic_trace H hv he hl hc,mul_comm (2:ℝ)] at z
  linarith [(mul_le_mul_iff_right₀ (pow_pos hl _)).mp z]

open Filter Asymptotics

theorem short_eventually (hr : Regime p (bond κ) (activity κ h))
    {S : ∀ n, Spectrum n} {cube cyl : ℕ → ℝ}
    (hD : ∀ k, PhysicalData κ h k (S k) (cube k) (cyl k)) :
    ∀ᶠ k in atTop, (S k).trace (ticks k) ≤ 1 := by
  filter_upwards [eventually_ge_atTop 3, ticks_small hr.interaction.le] with k hk hs
  let _ : NeZero k := ⟨by omega⟩
  exact short_trace hk hr (hD k) (ticks_ge k) hs

/-- The finite hypotheses and logarithmic-time trace estimate are
derived. The two asymptotic comparisons below are separate inputs. -/
theorem estimator_from_bulk (hr : Regime p (bond κ) (activity κ h))
    {S : ∀ n, Spectrum n} {m δ C bulk : ℝ} {cube cyl : ℕ → ℝ}
    (hD : ∀ k, PhysicalData κ h k (S k) (cube k) (cyl k))
    (hm : 0 < m) (hd : 0 < δ) (hc : 0 ≤ C)
    (hgap : ∀ d : ℝ, 0 < d → ∀ᶠ k in atTop, (S k).Gap (m-d))
    (hthird : ∀ᶠ k : ℕ in atTop, |(k : ℝ)^3 * (cube k - bulk) - 3 * (S k).winding| ≤
      C * rate (m+δ) k) :
    ∃ Δ : ℝ, 0 < Δ ∧ ((fun k => estimate (S k) (cyl k) - bulk) =O[atTop]
      (fun k => rate (m+Δ) k / (k : ℝ)^3)) :=
  physical_estimator hr hD hm (div_pos (by norm_num) (log_pos (by norm_num))) hd hc
    ticks_upper (short_eventually hr hD) hgap hthird

end Spin

#print axioms Spin.strip_gauge
#print axioms Spin.increment_bound
#print axioms Spin.short_trace
#print axioms Spin.short_eventually
#print axioms Spin.estimator_from_bulk
