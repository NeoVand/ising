import IsingBounds.HighTempMean
import IsingBounds.Uniform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Discrete summation by parts for the zero-field pressure tail

The two sequences in the ratio lemma tend to zero. Comparing their first
differences on a final interval and telescoping proves the ratio limit.
-/
noncomputable section
open Filter Topology Finset
namespace IsingBounds.PowerTail
open HighTemp

theorem ratio_of_differences {x y z : ℕ → ℝ} {A B : ℝ}
    (hx : Tendsto x atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 0))
    (hy' : ∀ᶠ n in atTop, 0 < y n) (hz : ∀ᶠ n in atTop, 0 < z n) (hb : 0 < B)
    (hf : Tendsto (fun n => (x n - x (n+1)) / z n) atTop (𝓝 A))
    (hg : Tendsto (fun n => (y n - y (n+1)) / z n) atTop (𝓝 B)) :
    Tendsto (fun n => x n / y n) atTop (𝓝 (A/B)) := by
  have hd := hf.div hg hb.ne'
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let L := A/B
  have he2 : 0 < ε/2 := by positivity
  have bound : ∀ᶠ n in atTop,
      |(x n-x (n+1)) - L*(y n-y (n+1))| ≤ ε/2*(y n-y (n+1)) := by
    filter_upwards [hz, hg.eventually (lt_mem_nhds hb),
      Metric.tendsto_nhds.mp hd _ he2] with n hzn hgn hdn
    have hp : 0 < y n-y (n+1) := by
      simpa only [zero_mul] using (lt_div_iff₀ hzn).mp hgn
    rw [Pi.div_apply, Real.dist_eq, div_div_div_cancel_right₀ hzn.ne', div_sub' hp.ne',
      abs_div, abs_of_pos hp, div_lt_iff₀ hp, mul_comm _ (A/B)] at hdn
    exact hdn.le
  obtain ⟨N,hN⟩ := eventually_atTop.mp bound
  filter_upwards [eventually_ge_atTop N, hy'] with n hn hyn
  have hs (m : ℕ) (hm : n ≤ m) : |(x n-x m)-L*(y n-y m)| ≤ ε/2*(y n-y m) := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [show (x n-x (m+1))-L*(y n-y (m+1)) =
        ((x n-x m)-L*(y n-y m))+((x m-x (m+1))-L*(y m-y (m+1))) by ring]
      refine (abs_add_le _ _).trans ((add_le_add ih (hN m (hn.trans hm))).trans ?_)
      exact le_of_eq (by ring)
  have hn' : |(x n-0)-L*(y n-0)| ≤ ε/2*(y n-0) := by
    apply le_of_tendsto_of_tendsto
      ((hx.const_sub (x n)).sub ((hy.const_sub (y n)).const_mul L)).abs
      ((hy.const_sub (y n)).const_mul (ε/2))
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hs m hm
  rw [sub_zero,sub_zero] at hn'
  rw [Real.dist_eq, div_sub' hyn.ne', abs_div, abs_of_pos hyn, div_lt_iff₀ hyn,
    mul_comm _ (A/B)]
  exact hn'.trans_lt (mul_lt_mul_of_pos_right (by linarith) hyn)

/-- Original error plus the boundary term from summation by parts. -/
def R (G : ℕ → ℝ) (p : ℝ) (n : ℕ) :=
  fillTail G 0 (n-1) 1 - p + S G n * seriesWeight (n-1) 1

theorem weight {n : ℕ} (hn : 0 < n) :
    seriesWeight (n-1) 1 = 1 / ((n:ℝ)*(n+1)*(n+2)) := by
  rw [seriesWeight_one, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel,
    show (n:ℝ)-1+2 = n+1 by ring, show (n:ℝ)-1+3 = n+2 by ring]

theorem step (G : ℕ → ℝ) (p : ℝ) {n : ℕ} (hn : 0 < n) :
    R G p n - R G p (n+1) =
      3 * S G (n+1) / ((n:ℝ)*(n+1)*(n+2)*(n+3)) := by
  have hs : S G (n+1) = S G n + D G (n+1) := by rw [S, S, sum_range_succ]
  have hf := fillTail_step G 0 (n-1) 1
  rw [Nat.sub_add_cancel hn, show n-1+2 = n+1 by omega] at hf
  have hu : fillTail G 0 n 1 - fillTail G 0 (n-1) 1 = -D G (n+1)*seriesWeight (n-1) 1 := by
    rw [hf]
    field_simp
    ring
  have hw : seriesWeight (n-1) 1 - seriesWeight n 1 =
      3 / ((n:ℝ)*(n+1)*(n+2)*(n+3)) := by
    rw [weight hn, seriesWeight_one]
    field_simp
    ring
  unfold R
  rw [Nat.add_sub_cancel, hs, mul_comm 3, mul_div_assoc, ← hw]
  linear_combination -hu

theorem shift (a : ℝ) : Tendsto (fun n : ℕ => ((n:ℝ)+a)/n) atTop (𝓝 1) := by
  have h := (tendsto_natCast_atTop_atTop.const_div_atTop a).const_add 1
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp

theorem shifted_S {G : ℕ → ℝ} {ρ B : ℝ}
    (hS : Tendsto (fun n => S G n / (n:ℝ)^ρ) atTop (𝓝 B)) :
    Tendsto (fun n : ℕ => S G (n+1) / (n:ℝ)^ρ) atTop (𝓝 B) := by
  have h := (hS.comp (tendsto_add_atTop_nat 1)).mul
    ((shift 1).rpow_const (p := ρ) (Or.inl one_ne_zero))
  rw [Real.one_rpow, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Function.comp_apply, Nat.cast_succ, Real.div_rpow (by positivity) (by positivity)]
  field_simp

end IsingBounds.PowerTail
