import IsingBounds.Tauberian
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Karamata's argument for nonnegative arrays

Polynomial moments of the exponentially tilted rows determine all continuous
tests on [0,1] by Weierstrass approximation. The reference integral uses the
Gamma density in the logarithmic coordinate.
-/
noncomputable section
open Filter Topology MeasureTheory Real Finset
namespace IsingBounds.Karamata
open Taub

def density (ρ x : ℝ) := exp (-x) * x ^ (ρ-1)
def ref (ρ : ℝ) (f : ℝ → ℝ) := ∫ x in Set.Ioi (0:ℝ), density ρ x * f (exp (-x))
def row (w : ℕ → ℕ → ℝ) (n : ℕ) (f : ℝ → ℝ) := ∑' j : ℕ, w n j * f (z n ^ j)

theorem exp_mem {x : ℝ} (hx : 0 < x) : exp (-x) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr hx.le)⟩

theorem density_pos {x : ℝ} (ρ : ℝ) (hx : 0 < x) : 0 < density ρ x :=
  mul_pos (exp_pos _) (rpow_pos_of_pos hx _)

theorem ref_integrable {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn (fun x => density ρ x * f (exp (-x))) (Set.Ioi 0) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  have hi : IntegrableOn (density ρ) (Set.Ioi 0) := GammaIntegral_convergent hρ
  apply (hi.integrable.mul_const B).mono'
  · exact hi.aestronglyMeasurable.mul (hf.comp (continuous_exp.comp continuous_neg)).aestronglyMeasurable
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (density_pos ρ hx)]
  exact mul_le_mul_of_nonneg_left (hB _ (exp_mem hx)) (density_pos ρ hx).le

theorem ref_mono {ρ : ℝ} (hρ : 0 < ρ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) {δ : ℝ}
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ g x + δ) :
    ref ρ f ≤ ref ρ g + Gamma ρ * δ := by
  have hi : IntegrableOn (density ρ) (Set.Ioi 0) := GammaIntegral_convergent hρ
  have he : Gamma ρ = ∫ x in Set.Ioi (0:ℝ), density ρ x := Gamma_eq_integral hρ
  rw [ref, ref, he, ← integral_mul_const,
    ← integral_add (ref_integrable hρ hg) (hi.integrable.mul_const δ)]
  apply setIntegral_mono_on (ref_integrable hρ hf)
    ((ref_integrable hρ hg).integrable.add (hi.integrable.mul_const δ)) measurableSet_Ioi
  intro x hx
  rw [Pi.add_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h _ (exp_mem hx)) (density_pos ρ hx).le

theorem ref_monomial {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) (c : ℝ) :
    ref ρ (fun x => c * x^k) = c * ((1 / ((k:ℝ)+1))^ρ * Gamma ρ) := by
  rw [ref, ← integral_rpow_mul_exp_neg_mul_Ioi hρ (by positivity : (0:ℝ) < k+1),
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  dsimp only [density]
  rw [← Real.exp_nat_mul, show -(((k:ℝ)+1)*x) = -x + k*(-x) by ring, Real.exp_add]
  ring

structure Moments (w : ℕ → ℕ → ℝ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  nn : ∀ n j, 0 ≤ w n j
  sm : ∀ n, 0 < n → Summable (w n)
  rays : ∀ k : ℕ, Tendsto (fun n => row w n (fun x => x^k)) atTop
    (𝓝 ((1/((k:ℝ)+1))^ρ * Gamma ρ))

namespace Moments
variable {w : ℕ → ℕ → ℝ} {ρ : ℝ} (m : Moments w ρ)
include m

theorem row_summable {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ} (hf : Continuous f) :
    Summable (fun j => w n j * f (z n ^ j)) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  apply Summable.of_norm_bounded ((m.sm n hn).mul_right B)
  intro j
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (m.nn n j)]
  exact mul_le_mul_of_nonneg_left
    (hB _ ⟨pow_nonneg (z_pos n).le _,pow_le_one₀ (z_pos n).le (z_lt hn).le⟩) (m.nn n j)

theorem row_mono {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) {δ : ℝ}
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ g x + δ) :
    row w n f ≤ row w n g + (∑' j, w n j) * δ := by
  rw [row,row, ← tsum_mul_right,
    ← (m.row_summable hn hg).tsum_add ((m.sm n hn).mul_right δ)]
  apply (m.row_summable hn hf).tsum_le_tsum _
    ((m.row_summable hn hg).add ((m.sm n hn).mul_right δ))
  intro j
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (h _ ⟨pow_nonneg (z_pos n).le _,pow_le_one₀ (z_pos n).le (z_lt hn).le⟩) (m.nn n j)

theorem poly (p : Polynomial ℝ) :
    Tendsto (fun n => row w n (fun x => p.eval x)) atTop
      (𝓝 (ref ρ (fun x => p.eval x))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hi := hp.add hq
    simp only [Polynomial.eval_add, ref, mul_add] at *
    rw [integral_add (ref_integrable m.pos p.continuous)
      (ref_integrable m.pos q.continuous)]
    apply hi.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [row, row, row, ← (m.row_summable hn p.continuous).tsum_add
      (m.row_summable hn q.continuous)]
    simp only [mul_add]
  | monomial k c =>
    simp only [Polynomial.eval_monomial, ref_monomial m.pos]
    apply ((m.rays k).const_mul c).congr'
    filter_upwards with n
    rw [row, row, ← tsum_mul_left]
    exact tsum_congr (fun j => by ring)

theorem tests {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n => row w n f) atTop (𝓝 (ref ρ f)) := by
  have hg := Gamma_pos_of_pos m.pos
  have ht : Tendsto (fun n => ∑' j, w n j) atTop (𝓝 (Gamma ρ)) := by
    simpa [row] using m.rays 0
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/(4*Gamma ρ)
  have hd : 0 < δ := by unfold δ; positivity
  have he : Gamma ρ * δ = ε/4 := by unfold δ; field_simp
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn δ hd
  have hl : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ p.eval x + δ := by
    intro x hx
    linarith [(abs_lt.mp (hp x hx)).1]
  have hu : ∀ x ∈ Set.Icc (0:ℝ) 1, p.eval x ≤ f x + δ := by
    intro x hx
    linarith [(abs_lt.mp (hp x hx)).2]
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds (show Gamma ρ < 2*Gamma ρ by linarith)),
    Metric.tendsto_nhds.mp (m.poly p) (ε/4) (by positivity)] with n hn h1 h2
  rw [Real.dist_eq] at h2 ⊢
  have h3 := mul_lt_mul_of_pos_right (show (∑' j, w n j) < 2*Gamma ρ from h1) hd
  rw [abs_lt]
  constructor
  · linarith [(abs_lt.mp h2).1, m.row_mono hn p.continuous hf hu,
      ref_mono m.pos hf p.continuous hl]
  · linarith [(abs_lt.mp h2).2, m.row_mono hn hf p.continuous hl,
      ref_mono m.pos p.continuous hf hu]

end Moments
end IsingBounds.Karamata
