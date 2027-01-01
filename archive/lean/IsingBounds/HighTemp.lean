import IsingBounds.HighTempMean
import IsingBounds.Uniform
import IsingBounds.PhaseField

/-!
# Exact leading zero-field tail at finite susceptibility

Summation by parts transfers a bound on the cumulative centered squares to
the omitted pressure. All estimates are on finite sums before taking a limit.
-/
noncomputable section
open Filter Topology Finset
namespace IsingBounds
namespace HighTemp

private def mass (m : ℕ) := 1 / (2 * ((m:ℝ)+1) * (m+2))
private def w (m : ℕ) := seriesWeight m 1
private def V (m : ℕ) := mass m + ((m:ℝ)+1) * w m
private def R (G : ℕ → ℝ) (χ : ℝ) (m : ℕ) := S G (m+1) - χ/2*((m:ℝ)+1)
private def F (G : ℕ → ℝ) (χ : ℝ) (m : ℕ) := fillTail G 0 m 1 - χ/2 * mass m
private def T (G : ℕ → ℝ) (χ : ℝ) (m : ℕ) := F G χ m + R G χ m * w m

private theorem mass_step (m : ℕ) : mass m - mass (m+1) = w m := by
  rw [w, seriesWeight_one, mass, mass]
  push_cast
  field_simp
  ring

private theorem mass_nonneg (m : ℕ) : 0 ≤ mass m := by unfold mass; positivity

private theorem w_pos (m : ℕ) : 0 < w m := by
  rw [w, seriesWeight_one]
  positivity

private theorem w_anti (m : ℕ) : w (m+1) ≤ w m := by
  simp only [w, seriesWeight_one]
  gcongr
  all_goals omega

private theorem V_step (m : ℕ) :
    V m - V (m+1) = ((m:ℝ)+2)*(w m - w (m+1)) := by
  unfold V
  push_cast
  linear_combination mass_step m

private theorem T_step (G : ℕ → ℝ) (χ : ℝ) (m : ℕ) :
    T G χ m - T G χ (m+1) = R G χ (m+1)*(w m - w (m+1)) := by
  have hr : R G χ (m+1) = R G χ m + D G (m+2) - χ/2 := by
    unfold R S
    rw [sum_range_succ _ (m+1)]
    push_cast
    ring
  have hf : fillTail G 0 (m+1) 1 - fillTail G 0 m 1 = -D G (m+2) * w m := by
    rw [fillTail_step, w]
    field_simp
    ring
  unfold T F
  rw [hr]
  linear_combination -hf - χ/2 * mass_step m

private theorem T_estimate {G : ℕ → ℝ} {χ ε : ℝ} {m : ℕ}
    (h : ∀ k ≥ m, |R G χ k| ≤ ε*((k:ℝ)+1)) (l : ℕ) (hl : m ≤ l) :
    |T G χ m - T G χ l| ≤ ε * (V m - V l) := by
  induction l, hl using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hs : |T G χ k - T G χ (k+1)| ≤ ε * (V k - V (k+1)) := by
      rw [T_step, V_step, abs_mul, abs_of_nonneg (sub_nonneg.mpr (w_anti k)), ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (w_anti k))
      simpa only [Nat.cast_succ, add_assoc, one_add_one_eq_two] using h (k+1) (by omega)
    refine (abs_sub_le _ (T G χ k) _).trans ((add_le_add ih hs).trans ?_)
    exact le_of_eq (by ring)

private theorem F_finite {G : ℕ → ℝ} {χ ε : ℝ} {m : ℕ} (he : 0 < ε)
    (h : ∀ k ≥ m, |R G χ k| ≤ ε*((k:ℝ)+1)) (l : ℕ) (hl : m ≤ l) :
    |F G χ m - F G χ l| ≤ ε * (mass m + 2*((m:ℝ)+1)*w m) := by
  have hb (k : ℕ) (hk : m ≤ k) : |F G χ k - T G χ k| ≤ ε * ((k:ℝ)+1)*w k := by
    rw [T, sub_add_cancel_left, abs_neg, abs_mul, abs_of_pos (w_pos k)]
    exact mul_le_mul_of_nonneg_right (h k hk) (w_pos k).le
  have ht := T_estimate h l hl
  have hb' := hb l hl
  rw [abs_sub_comm] at hb'
  refine (abs_sub_le _ (T G χ m) _).trans ?_
  have hu := abs_sub_le (T G χ m) (T G χ l) (F G χ l)
  unfold V at ht
  linarith only [hu, hb m le_rfl, ht, hb', mul_nonneg he.le (mass_nonneg l)]

private theorem F_bound {G : ℕ → ℝ} {χ ε p : ℝ} {m : ℕ} (he : 0 < ε)
    (h : ∀ k ≥ m, |R G χ k| ≤ ε*((k:ℝ)+1))
    (hp : Tendsto (fun k => seriesPartial G k 1) atTop (𝓝 p)) :
    |F G χ m - p| ≤ ε * (mass m + 2*((m:ℝ)+1)*w m) := by
  have hm : Tendsto mass atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall mass_nonneg) ?_
      (tendsto_natCast_atTop_atTop.const_div_atTop 1)
    filter_upwards [eventually_gt_atTop 0] with n hn
    apply one_div_le_one_div_of_le (by positivity : (0:ℝ) < n)
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have hf : Tendsto (F G χ) atTop (𝓝 p) := by
    have ht := seriesTail_tendsto (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
    unfold F fillTail
    simpa only [sub_zero, one_mul, mul_zero, add_zero] using
      (hp.add ht).sub (hm.const_mul (χ/2))
  apply le_of_tendsto (hf.const_sub (F G χ m)).abs
  filter_upwards [eventually_ge_atTop m] with l hl
  exact F_finite he h l hl

private theorem scaled_weight (m : ℕ) :
    ((m:ℝ)+1)^2 * (mass m + 2*((m:ℝ)+1)*w m) ≤ 3 := by
  rw [mass, w, seriesWeight_one]
  field_simp
  nlinarith [Nat.cast_nonneg (α:=ℝ) m]

private theorem F_small {b : ℕ → Box} {G : ℕ → ℝ} (s : Stable b G) {χ p : ℝ}
    (hc : Tendsto (fun t => bulkMag G t / ((1-t)/(1+t))) (𝓝[<] 1) (𝓝 χ))
    (hp : Tendsto (fun k => seriesPartial G k 1) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * (F G χ (n-1) - p)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he4 : 0 < ε/4 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (mean_estimate s hc he4)
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  let m := n-1
  have hem : (n:ℝ) = (m:ℝ)+1 := by exact_mod_cast (show n = m+1 by unfold m; omega)
  have h : ∀ k ≥ m, |R G χ k| ≤ ε/4*((k:ℝ)+1) := by
    intro k hk
    simpa only [R, Nat.cast_succ] using hN (k+1) (by unfold m at hk; omega)
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (sq_nonneg _), hem]
  have hs := mul_le_mul_of_nonneg_left (F_bound he4 h hp) (sq_nonneg ((m:ℝ)+1))
  have hw := mul_le_mul_of_nonneg_left (scaled_weight m) he4.le
  exact lt_of_le_of_lt hs (by linarith only [hw, he])

private theorem leading (χ : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * (χ/2 * mass (n-1))) atTop (𝓝 (χ/4)) := by
  have h0 : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_div_atTop 1
  have h := (h0.const_sub 1).const_mul (χ/4)
  rw [sub_zero, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [mass, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel,
    show (n:ℝ)-1+2 = n+1 by ring]
  field_simp
  ring

end HighTemp

namespace Stable
open HighTemp
variable {b : ℕ → Box} {G : ℕ → ℝ} (s : Stable b G) {χ p : ℝ}
include s

/-- Cesàro mean of the unnormalized Fejér squares at finite susceptibility. -/
theorem D_cesaro (hc : Tendsto (fun h => fieldMag G h / h) (𝓝[>] 0) (𝓝 χ)) :
    Tendsto (fun n : ℕ => (∑ j ∈ range n, D G (j+1)) / n) atTop (𝓝 (χ/2)) :=
  mean_limit s (susceptibility_iff.mp hc)

/-- At finite susceptibility the coefficient of n⁻² in the zero-field
tail is exactly χ/4. No pointwise convergence of D is assumed. -/
theorem tail_asymptotic
    (hc : Tendsto (fun h => fieldMag G h / h) (𝓝[>] 0) (𝓝 χ))
    (hp : Tendsto (fun k => seriesPartial G k 1) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * (fillTail G 0 (n-1) 1 - p)) atTop (𝓝 (χ/4)) := by
  have h := (F_small s (susceptibility_iff.mp hc) hp).add (leading χ)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards with n
  unfold F
  ring

end Stable
end IsingBounds
