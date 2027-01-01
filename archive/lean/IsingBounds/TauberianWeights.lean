import IsingBounds.Fejer
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr

/-!
# Transfer from powers to continuous tests

The rows can vary with the scale. This permits a uniform conclusion by
applying the same argument to any sequence of parameters.
-/
noncomputable section
open Filter Topology Finset
namespace IsingBounds.Taub

def z (n : ℕ) : ℝ := Real.exp (-(n:ℝ)⁻¹)

theorem z_pos (n : ℕ) : 0 < z n := Real.exp_pos _

theorem z_lt {n : ℕ} (hn : 0 < n) : z n < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))

theorem z_tendsto : Tendsto z atTop (𝓝 1) := by
  have h := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  unfold z
  simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp h

theorem z_pow (n j : ℕ) : z n ^ j = Real.exp (-(j:ℝ) / n) := by
  rw [z, ← Real.exp_nat_mul]
  congr 1
  ring

def term (a : ℕ → ℝ) (t : ℝ) (f : ℝ → ℝ) (j : ℕ) : ℝ :=
  (1-t)^2 * (a j * t^j) * f (t^j)

def test (a : ℕ → ℝ) (t : ℝ) (f : ℝ → ℝ) : ℝ := ∑' j, term a t f j

def abel (a : ℕ → ℝ) (t : ℝ) : ℝ := (1-t)^2 * ∑' j : ℕ, a j * t^j

theorem first_moment {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun j : ℕ => (j:ℝ) * t^j) (t / (1-t)^2) :=
  hasSum_coe_mul_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs, abs_of_nonneg ht])

theorem majorant {a : ℕ → ℝ} {B : ℝ} (ha : ∀ j, |a j| ≤ B * j)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ x ∈ Set.Icc (0:ℝ) 1, |f x| ≤ C) :
    Summable (term a t f) ∧ |test a t f| ≤ C * B * t := by
  have h := (((first_moment ht ht1).mul_left ((1-t)^2)).mul_left B).mul_left C
  have major : ∀ j : ℕ, ‖term a t f j‖ ≤ C * (B * ((1-t)^2 * (j * t^j))) := by
    intro j
    rw [Real.norm_eq_abs, term, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (pow_nonneg ht _)]
    have htj : t^j ∈ Set.Icc (0:ℝ) 1 := ⟨pow_nonneg ht _, pow_le_one₀ ht ht1.le⟩
    calc
      _ ≤ (1-t)^2 * (B * j * t^j) * C := by
        have hj := ha j
        have hfj := hf _ htj
        have hB := (abs_nonneg _).trans hj
        gcongr
      _ = _ := by ring
  have sm := Summable.of_norm_bounded h.summable major
  refine ⟨sm, ?_⟩
  rw [← Real.norm_eq_abs, test]
  have sn := Summable.of_nonneg_of_le (fun j => norm_nonneg _) major h.summable
  have upper := (norm_tsum_le_tsum_norm sn).trans
    (sn.tsum_le_tsum major h.summable)
  rw [h.tsum_eq, mul_div_cancel₀ _ (pow_ne_zero 2 (sub_pos.mpr ht1).ne')] at upper
  rwa [mul_assoc]

theorem term_summable {a : ℕ → ℝ} {B : ℝ} (ha : ∀ j, |a j| ≤ B * j)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) {f : ℝ → ℝ} (hf : Continuous f) :
    Summable (term a t f) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  exact (majorant ha ht ht1 (C := C) (f := f) (by simpa [Real.norm_eq_abs] using hC)).1

theorem test_monomial (a : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1)
    (k : ℕ) (c : ℝ) :
    test a t (fun x => c * x^k) =
      c * (((1-t)^2 / (1-t^(k+1))^2) * abel a (t^(k+1))) := by
  have h : 0 < 1-t^(k+1) := sub_pos.mpr (pow_lt_one₀ ht ht1 (by omega))
  unfold abel test
  rw [← mul_assoc ((1-t)^2 / _), div_mul_cancel₀ _ (pow_ne_zero 2 h.ne'),
    ← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro j
  dsimp only [term]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm (k+1), Nat.mul_add, pow_add, Nat.mul_one]
  ring

theorem test_poly {a : ℕ → ℕ → ℝ} {B : ℝ} (ha : ∀ n j, |a n j| ≤ B * j)
    (h : ∀ k : ℕ, Tendsto (fun n => abel (a n) (z n ^ (k+1))) atTop (𝓝 0))
    (p : Polynomial ℝ) :
    Tendsto (fun n => test (a n) (z n) (fun x => p.eval x)) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    apply (show Tendsto (fun n => test (a n) (z n) (fun x => p.eval x) +
        test (a n) (z n) (fun x => q.eval x)) atTop (𝓝 0) by
        simpa only [add_zero] using hp.add hq).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp' := term_summable (ha n) (z_pos n).le (z_lt hn) p.continuous
    have hq' := term_summable (ha n) (z_pos n).le (z_lt hn) q.continuous
    unfold test
    rw [← hp'.tsum_add hq']
    simp [term, mul_add]
  | monomial k c =>
    have h0 : Tendsto (fun n => ((1-z n)^2 / (1-z n^(k+1))^2) *
        abel (a n) (z n ^ (k+1))) atTop (𝓝 0) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        _ (tendsto_iff_norm_sub_tendsto_zero.mp (h k))
      filter_upwards [eventually_gt_atTop 0] with n hn
      have h1 := z_lt hn
      have h2 : z n ^ (k+1) ≤ z n := by
        rw [pow_succ]
        exact mul_le_of_le_one_left (z_pos n).le (pow_le_one₀ (z_pos n).le h1.le)
      have h3 : (1-z n)^2 / (1-z n^(k+1))^2 ≤ 1 := by
        apply div_le_one_of_le₀ _ (sq_nonneg _)
        gcongr
      simp only [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg
        (show 0 ≤ (1-z n)^2 / (1-z n^(k+1))^2 by positivity)]
      exact mul_le_of_le_one_left (abs_nonneg _) h3
    have hc := h0.const_mul c
    rw [mul_zero] at hc
    apply hc.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Polynomial.eval_monomial]
    exact (test_monomial (a n) (z_pos n).le (z_lt hn) k c).symm


theorem test_continuous {a : ℕ → ℕ → ℝ} {B : ℝ} (hB : 0 < B)
    (ha : ∀ n j, |a n j| ≤ B * j)
    (h : ∀ k : ℕ, Tendsto (fun n => abel (a n) (z n ^ (k+1))) atTop (𝓝 0))
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n => test (a n) (z n) f) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn
    (ε/(2*B)) (by positivity)
  have h0 := Metric.tendsto_nhds.mp (test_poly ha h p) (ε/2) (by positivity)
  filter_upwards [h0, eventually_gt_atTop 0] with n hn hn'
  have sm := term_summable (ha n) (z_pos n).le (z_lt hn') hf
  have sp := term_summable (ha n) (z_pos n).le (z_lt hn') p.continuous
  have h1 := (majorant (ha n) (z_pos n).le (z_lt hn')
    (f := fun x => p.eval x - f x) (C := ε/(2*B)) (fun x hx => (hp x hx).le)).2
  have h2 : dist (test (a n) (z n) (fun x => p.eval x)) (test (a n) (z n) f) ≤ ε/2 := by
    rw [Real.dist_eq, test, test, ← sp.tsum_sub sm]
    apply le_trans _ (show ε/(2*B)*B*z n ≤ ε/2 by
      rw [show ε/(2*B)*B = ε/2 by field_simp]
      exact mul_le_of_le_one_right (by positivity) (z_lt hn').le)
    simpa only [test, term, mul_sub] using h1
  rw [dist_comm] at h2
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add_of_le_of_lt h2 hn).trans_eq (by ring))

end IsingBounds.Taub
