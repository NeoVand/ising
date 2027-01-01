import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
Two-dimensional Laplace theorem for an isolated minimum with isotropic Hessian,
as in Theorem 5 for the simple cubic lattice. No analyticity of a global
dispersion is assumed. The Taylor bounds below refer to unscaled momenta.
-/
open Real MeasureTheory Filter Topology Asymptotics
noncomputable section
namespace IsingLaplace
abbrev Plane := ℝ × ℝ
def S (x : Plane) := x.1 ^ 2 + x.2 ^ 2
def G (b : ℝ) (x : Plane) := exp (-(b * S x))

lemma S_pos (x : Plane) : 0 ≤ S x := by unfold S; positivity

lemma S_smul (x : Plane) (r : ℝ) : S (r • x) = r^2 * S x := by
  simp [S, mul_pow, mul_add]

lemma gauss_factor (b : ℝ) :
    G b = fun x : Plane => exp (-b * x.1^2) * exp (-b * x.2^2) := by
  funext x
  rw [← Real.exp_add]
  simp [G, S, mul_add, add_comm]

lemma gauss_integrable {b : ℝ} (hb : 0 < b) : Integrable (G b) := by
  rw [gauss_factor]
  exact (integrable_exp_neg_mul_sq hb).mul_prod (integrable_exp_neg_mul_sq hb)

lemma gauss_eval {b : ℝ} (hb : 0 < b) : (∫ x, G b x) = π/b := by
  rw [gauss_factor]
  change (∫ x : Plane, exp (-b*x.1^2)*exp (-b*x.2^2)
    ∂((volume : Measure ℝ).prod volume)) = _
  rw [integral_prod_mul (fun x => exp (-b*x^2)) (fun x => exp (-b*x^2)),
    integral_gaussian, ← sq, Real.sq_sqrt (by positivity)]

lemma tangent (u v : ℝ) : (1 - (u-v)) * exp (-v) ≤ exp (-u) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (v-u)) (Real.exp_pos (-v)).le
  rw [← Real.exp_add, show v-u + -v = -u by ring] at h
  convert h using 2
  ring

lemma exp_error {u v t : ℝ} (hu : t ≤ u) (hv : t ≤ v) :
    |exp (-u) - (1 - (u-v)) * exp (-v)| ≤ (u-v)^2 * exp (-t) := by
  have h := tangent u v
  have h' := tangent v u
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  have h₁ : exp (-u) - (1-(u-v))*exp (-v) ≤ (u-v) * (exp (-v)-exp (-u)) := by
    linarith
  refine h₁.trans ?_
  rcases le_total v u with hle|hle
  · have hd : exp (-v) - exp (-u) ≤ (u-v) * exp (-v) := by linarith
    calc
      _ ≤ (u-v)*((u-v)*exp (-v)) := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hle)
      _ = (u-v)^2 * exp (-v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hv)) (sq_nonneg _)
  · have hd : exp (-u) - exp (-v) ≤ (v-u) * exp (-u) := by linarith
    calc
      _ = (v-u)*(exp (-u)-exp (-v)) := by ring
      _ ≤ (v-u)*((v-u)*exp (-u)) := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hle)
      _ = (u-v)^2 * exp (-u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hu)) (sq_nonneg _)

def M (b : ℝ) := (1 + 8/b)^4

lemma envelope {s b : ℝ} (hs : 0 ≤ s) (hb : 0 < b) :
    (1+s)^4 * exp (-(b*s)) ≤ M b * exp (-(b/2*s)) := by
  have h : 1+s ≤ (1+8/b)*exp (b*s/8) := by
    have h1 : 1 ≤ exp (b*s/8) := Real.one_le_exp (by positivity)
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b*s/8)) (by positivity : 0 ≤ 8/b)
    have he : (8/b)*(b*s/8+1) = s+8/b := by field_simp
    rw [he] at h2
    linarith [show 0 ≤ 8/b by positivity]
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 4)
    (Real.exp_pos _).le) ?_
  rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  unfold M
  exact le_of_eq (by push_cast; ring_nf)

structure Well where
  D : Set Plane
  E : Plane → ℝ
  Q : Plane → ℝ
  a : ℝ
  b : ℝ
  C : ℝ
  hb : 0 < b
  hba : b ≤ a
  hC : 1 ≤ C
  domain : MeasurableSet D
  energy : Measurable E
  quartic : Measurable Q
  hom : ∀ r x, Q (r • x) = (r:ℝ)^4 * Q x
  bound : ∀ x, |Q x| ≤ C * (S x)^2
  trim : ∀ x ∉ D, 1 ≤ C * S x
  lower : ∀ x ∈ D, b * S x ≤ E x
  delta : ∀ x ∈ D, |E x - a * S x| ≤ C * (S x)^2
  taylor : ∀ x ∈ D, |E x - a * S x - Q x| ≤ C * (S x)^3

namespace Well
variable (w : Well)
lemma a_pos : 0 < w.a := lt_of_lt_of_le w.hb w.hba
lemma C_pos : 0 < w.C := lt_of_lt_of_le zero_lt_one w.hC
def weight (n : ℝ) := w.D.indicator (fun x => exp (-(n*w.E x)))
def scaled (n : ℝ) (x : Plane) := w.weight n ((√n)⁻¹ • x)
def main (n : ℝ) (x : Plane) := (1-w.Q x/n)*G w.a x
def errConst := 2*w.C^2*M w.b

lemma S_scale {n : ℝ} (hn : 0 < n) (x : Plane) :
    S ((√n)⁻¹ • x) = S x/n := by
  rw [S_smul, inv_pow, Real.sq_sqrt hn.le]
  ring

lemma Q_scale {n : ℝ} (hn : 0 < n) (x : Plane) :
    w.Q ((√n)⁻¹ • x) = w.Q x / n^2 := by
  rw [w.hom, inv_pow, show √n ^ 4 = n^2 by rw [show 4=2*2 by decide, pow_mul, Real.sq_sqrt hn.le]]
  ring


lemma smallPower {s : ℝ} (hs : 0 ≤ s) {k : ℕ} (hk : k ≤ 4) :
    s^k ≤ (1+s)^4 :=
  (pow_le_pow_left₀ hs (show s ≤ 1+s by linarith) k).trans
    (pow_le_pow_right₀ (by linarith) hk)

lemma point_inside {n : ℝ} (hn : 0 < n) (x : Plane) (h : (√n)⁻¹ • x ∈ w.D) :
    n^2 * |w.scaled n x - w.main n x| ≤
      (w.C^2*(S x)^4 + w.C*(S x)^3) * G w.b x := by
  let u := n*w.E ((√n)⁻¹ • x)
  let v := w.a*S x
  have hu : w.b*S x ≤ u := by
    have hl := w.lower _ h
    rw [S_scale hn] at hl
    unfold u
    field_simp at hl
    simpa only [one_div] using hl
  have hv : w.b*S x ≤ v := mul_le_mul_of_nonneg_right w.hba (S_pos x)
  have h1 : n*|u-v| ≤ w.C*(S x)^2 := by
    have he := w.delta _ h
    rw [S_scale hn] at he
    have heq : u-v = n*(w.E ((√n)⁻¹ • x) - w.a*(S x/n)) := by
      unfold u v
      field_simp
    rw [heq, abs_mul, abs_of_pos hn, ← mul_assoc]
    apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ n*n)).trans
    exact le_of_eq (by field_simp)
  have h2 : n^2*|v-u+w.Q x/n| ≤ w.C*(S x)^3 := by
    have he := w.taylor _ h
    rw [S_scale hn, w.Q_scale hn] at he
    have heq : v-u+w.Q x/n = -(n*(w.E ((√n)⁻¹ • x) - w.a*(S x/n)- w.Q x/n^2)) := by
      unfold u v
      field_simp
      ring
    rw [heq, abs_neg, abs_mul, abs_of_pos hn, ← mul_assoc]
    apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ n^2 * n)).trans
    exact le_of_eq (by field_simp)

  have h3 : n^2*(u-v)^2 ≤ w.C^2*(S x)^4 := by
    have hs := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, sq_abs, mul_pow, ← pow_mul] at hs
    exact hs
  unfold scaled weight main
  rw [Set.indicator_of_mem h]
  change n^2*|exp (-u)-(1-w.Q x/n)*exp (-v)| ≤ _
  have ht : exp (-u) - (1-w.Q x/n)*exp (-v) =
      exp (-u) - (1-(u-v))*exp (-v)+(v-u+w.Q x/n)*exp (-v) := by ring
  rw [ht]
  refine le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg n)) ?_
  rw [mul_add, add_mul _ _ (G w.b x), abs_mul, abs_of_pos (exp_pos _)]
  refine add_le_add ?_ ?_
  · apply (mul_le_mul_of_nonneg_left (exp_error hu hv) (sq_nonneg n)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 (exp_pos _).le
  · rw [← mul_assoc]
    exact mul_le_mul h2 (exp_le_exp.mpr (neg_le_neg hv)) (exp_pos _).le
      (mul_nonneg w.C_pos.le (pow_nonneg (S_pos x) _))

lemma point_outside {n : ℝ} (hn : 0 < n) (x : Plane) (h : (√n)⁻¹ • x ∉ w.D) :
    n^2 * |w.scaled n x - w.main n x| ≤
      (w.C^2*(S x)^2 + w.C^2*(S x)^3) * G w.b x := by
  have ht := w.trim _ h
  rw [S_scale hn] at ht
  have hs : n ≤ w.C * S x := by field_simp at ht; linarith
  have ht2 : n^2*|1-w.Q x/n| ≤ w.C^2*(S x)^2+w.C^2*(S x)^3 := by
    rw [← abs_of_pos (sq_pos_of_pos hn), ← abs_mul,
      show n^2*(1-w.Q x/n) = n^2-n*w.Q x by field_simp]
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (sq_nonneg n), abs_mul, abs_of_pos hn]
    have hsq := pow_le_pow_left₀ hn.le hs 2
    rw [mul_pow] at hsq
    refine add_le_add hsq ?_
    apply (mul_le_mul hs (w.bound x) (abs_nonneg _) (hn.le.trans hs)).trans
    exact le_of_eq (by ring)
  unfold scaled weight main
  rw [Set.indicator_of_notMem h, zero_sub, abs_neg, abs_mul,
    abs_of_pos (show 0 < G w.a x from exp_pos _), ← mul_assoc]
  exact mul_le_mul ht2 (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right w.hba (S_pos x))))
    (exp_pos _).le (by have := S_pos x; positivity)


lemma pointwise {n : ℝ} (hn : 0 < n) (x : Plane) :
    n^2 * |w.scaled n x - w.main n x| ≤ w.errConst * G (w.b/2) x := by
  have hs := S_pos x
  have hc := w.C_pos
  have C2 : w.C ≤ w.C^2 := by nlinarith [w.hC]
  have h₀ : 0 ≤ G w.b x := (exp_pos _).le
  have hbase : n^2 * |w.scaled n x - w.main n x| ≤
      (w.C^2*(1+S x)^4 + w.C^2*(1+S x)^4) * G w.b x := by
    by_cases hx : (√n)⁻¹ • x ∈ w.D
    · apply (w.point_inside hn x hx).trans
      apply mul_le_mul_of_nonneg_right _ h₀
      exact add_le_add (mul_le_mul_of_nonneg_left (smallPower hs (by decide : 4 ≤ 4)) (sq_nonneg _))
        (mul_le_mul C2 (smallPower hs (by decide : 3 ≤ 4)) (by positivity) (sq_nonneg _))
    · apply (w.point_outside hn x hx).trans
      apply mul_le_mul_of_nonneg_right _ h₀
      exact add_le_add (mul_le_mul_of_nonneg_left (smallPower hs (by decide : 2 ≤ 4)) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (smallPower hs (by decide : 3 ≤ 4)) (sq_nonneg _))
  apply hbase.trans
  unfold G errConst
  rw [← two_mul, ← mul_assoc, mul_assoc (2*w.C^2), mul_assoc (2*w.C^2)]
  exact mul_le_mul_of_nonneg_left (envelope hs w.hb) (by positivity)

lemma weighted_integrable : Integrable (fun x => w.Q x * G w.a x) := by
  have ha := w.a_pos
  have hq := w.quartic
  have hc := w.C_pos
  refine ((gauss_integrable (half_pos ha)).const_mul (w.C*M w.a)).mono' ?_ ?_
  · unfold G S
    fun_prop
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < G w.a x from exp_pos _)]
    have hb := (w.bound x).trans
      (mul_le_mul_of_nonneg_left (smallPower (S_pos x) (by decide : 2 ≤ 4)) hc.le)
    apply (mul_le_mul_of_nonneg_right hb (show 0 ≤ G w.a x from (exp_pos _).le)).trans
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (envelope (S_pos x) ha) hc.le


lemma scaled_integrable {n : ℝ} (hn : 0 < n) : Integrable (w.scaled n) := by
  refine (gauss_integrable w.hb).mono' ?_ ?_
  · have he := w.energy
    have h : Measurable (w.weight n) := by
      exact Measurable.indicator (by fun_prop) w.domain
    exact (h.comp (show Measurable (fun x : Plane => (√n)⁻¹ • x) by fun_prop)).aestronglyMeasurable
  · filter_upwards with x
    unfold scaled weight
    rw [Real.norm_eq_abs]
    by_cases h : (√n)⁻¹ • x ∈ w.D
    · rw [Set.indicator_of_mem h, abs_of_pos (exp_pos _)]
      apply exp_le_exp.mpr
      apply neg_le_neg
      have hl := w.lower _ h
      rw [S_scale hn] at hl
      field_simp at hl
      simpa only [one_div] using hl
    · rw [Set.indicator_of_notMem h, abs_zero]
      exact (exp_pos _).le

lemma main_eq (n : ℝ) :
    w.main n = fun x => G w.a x - (w.Q x * G w.a x) / n := by
  funext x
  unfold main
  ring

lemma main_integrable (n : ℝ) : Integrable (w.main n) := by
  rw [w.main_eq]
  exact (gauss_integrable w.a_pos).sub (w.weighted_integrable.div_const n)

def moment := ∫ x, w.Q x * G w.a x
def c₁ := -w.moment / (π / w.a)
def integral (n : ℝ) := ∫ x, w.weight n x

lemma rescale {n : ℝ} (hn : 0 < n) :
    (∫ x, w.scaled n x) = n*w.integral n := by
  unfold scaled
  rw [Measure.integral_comp_smul]
  have dim : Module.finrank ℝ Plane = 2 := by simp [Plane, Module.finrank_prod]
  rw [dim, inv_pow, inv_inv, Real.sq_sqrt hn.le, abs_of_pos hn, smul_eq_mul]
  rfl

lemma exact_main {n : ℝ} (hn : 0 < n) :
    (∫ x, w.main n x) = π/w.a*(1+w.c₁/n) := by
  rw [w.main_eq, integral_sub (gauss_integrable w.a_pos) (w.weighted_integrable.div_const n),
      integral_div, gauss_eval w.a_pos]
  change π / w.a - w.moment / n = _
  unfold c₁
  have := w.a_pos
  field_simp
  ring

/-- Explicit bound, in the *unscaled* integral over the original domain.
This controls both the Taylor remainder and the cutoff at the boundary. -/
theorem bound_laplace {n : ℝ} (hn : 0 < n) :
    n^2 * |n*w.integral n - π/w.a*(1+w.c₁/n)| ≤ w.errConst*(π/(w.b/2)) := by
  have bound :=
    norm_integral_le_of_norm_le
      (f := fun x => n^2*(w.scaled n x - w.main n x))
      ((gauss_integrable (half_pos w.hb)).const_mul w.errConst)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg n)]
        exact w.pointwise hn x)
  rw [integral_const_mul, integral_sub (w.scaled_integrable hn) (w.main_integrable n),
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg n),
    w.rescale hn, w.exact_main hn, integral_const_mul, gauss_eval (half_pos w.hb)] at bound
  exact bound


def relative (n : ℕ) := (n:ℝ)*w.integral n/(π/w.a) - (1+w.c₁/n)

theorem laplace : w.relative =O[atTop] fun n : ℕ => ((n:ℝ)^2)⁻¹ := by
  have hπ : 0 < π/w.a := div_pos pi_pos w.a_pos
  refine IsBigO.of_bound (w.errConst*(π/(w.b/2)) / (π/w.a)) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ((n:ℝ)^2)⁻¹)]
  have heq : w.relative n = ((n:ℝ)*w.integral n - π/w.a*(1+w.c₁/n)) / (π/w.a) := by
    unfold relative
    rw [sub_div, mul_div_cancel_left₀ _ hπ.ne']
  rw [heq, abs_div, abs_of_pos hπ, ← div_eq_mul_inv, div_right_comm _ (π/w.a)]
  apply div_le_div_of_nonneg_right _ hπ.le
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact w.bound_laplace hn'

/-- Leading coefficient in the normalization of the cubic pressure. For an
isotropic curvature J = j I, a = 1/(2 j), so 1/(4 π a) = j/(2 π). -/
theorem pressure_identity (m : ℝ) {n : ℕ} (hn : 0 < n) :
    3/(n:ℝ) * (exp (-(m*n)) * w.integral n / (2*π)^2) =
    3 / (4*π*w.a*(n:ℝ)^2) * exp (-(m*n)) * (1+w.c₁/n+w.relative n) := by
  unfold relative
  have ha := w.a_pos
  have hr : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp
  ring

end Well
end IsingLaplace
#print axioms IsingLaplace.gauss_eval
#print axioms IsingLaplace.exp_error
#print axioms IsingLaplace.envelope
#print axioms IsingLaplace.Well.point_inside
#print axioms IsingLaplace.Well.point_outside
#print axioms IsingLaplace.Well.weighted_integrable
#print axioms IsingLaplace.Well.rescale
#print axioms IsingLaplace.Well.bound_laplace
#print axioms IsingLaplace.Well.laplace
#print axioms IsingLaplace.Well.pressure_identity

