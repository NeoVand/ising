import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three magnetic readings and the derivative of the regularized Mellin transform

The common leading power, the decaying field residual and the local Mellin
representation are hypotheses. These arguments do not construct a torus law,
locate Lee–Yang zeros or establish the analytic continuation.
-/

open Filter Topology
noncomputable section
namespace IsingMagnetic

/-- Evaluate on L(t), L(2t), L(4t) in that order. -/
def estimate (x y z : ℝ) : ℝ := (y^2 - x*z) / (x - 2*y + z)

/-- The exact cancellation of the leading power and constant term.
Here b is the power evaluated at the first field and r is the dilation ratio. -/
theorem cancellation (A b r e f g : ℝ) :
    let x := b - A + e
    let y := r * b - A + f
    let z := r^2 * b - A + g
    x - 2*y + z = b*(r-1)^2 + (e - 2*f + g) ∧
    y^2 - x*z - A*(x - 2*y + z) =
      b*(2*r*f - g - r^2*e) + (f^2 - e*g) := by
  dsimp
  constructor <;> ring

/-- An exact pure power minus a constant gives the constant at finite field. -/
theorem exact_power (A : ℝ) {b r : ℝ} (hb : 0 < b) (hr : 1 < r) :
    estimate (b - A) (r*b - A) (r^2*b - A) = A := by
  have hd : 0 < b - A - 2*(r*b - A) + (r^2*b - A) := by
    have h := mul_pos hb (sq_pos_of_pos (sub_pos.mpr hr))
    linarith
  apply (div_eq_iff hd.ne').mpr
  ring

/-- In a general limit, assume the leading scale tends to infinity and
the three absolute errors vanish. No relative error hypothesis is needed. -/
theorem estimate_limit {ι : Type*} {l : Filter ι}
    {b e f g : ι → ℝ} {r A : ℝ} (hr : 1 < r) (hb : Tendsto b l atTop)
    (he : Tendsto e l (𝓝 0)) (hf : Tendsto f l (𝓝 0)) (hg : Tendsto g l (𝓝 0)) :
    let x := fun t => b t - A + e t
    let y := fun t => r * b t - A + f t
    let z := fun t => r^2 * b t - A + g t
    (∀ᶠ t in l, 0 < x t - 2*y t + z t) ∧
      Tendsto (fun t => estimate (x t) (y t) (z t)) l (𝓝 A) := by
  intro x y z
  let d := fun t => x t - 2*y t + z t
  have hden : Tendsto (fun t => d t / b t) l (𝓝 ((r-1)^2)) := by
    have h := (((he.sub (hf.const_mul 2)).add hg).div_atTop hb).const_add ((r-1)^2)
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [hb.eventually (eventually_gt_atTop 0)] with t ht
    have hd : d t = _ := (cancellation A (b t) r (e t) (f t) (g t)).1
    rw [hd]
    field_simp
  have hp := sq_pos_of_pos (sub_pos.mpr hr)
  have hpos : ∀ᶠ t in l, 0 < d t := by
    filter_upwards [hden.eventually (lt_mem_nhds hp),
      hb.eventually (eventually_gt_atTop 0)] with t hd ht
    simpa only [zero_mul] using (lt_div_iff₀ ht).mp hd
  refine ⟨hpos, ?_⟩
  have hnum : Tendsto (fun t => (y t ^ 2 - x t*z t - A*d t) / b t) l (𝓝 0) := by
    have h := (((hf.const_mul (2*r)).sub hg).sub (he.const_mul (r^2))).add
      (((hf.pow 2).sub (he.mul hg)).div_atTop hb)
    simp only [mul_zero, sub_zero, add_zero] at h
    apply h.congr'
    filter_upwards [hb.eventually (eventually_gt_atTop 0)] with t ht
    have hq : y t ^ 2 - x t*z t - A*d t = _ :=
      (cancellation A (b t) r (e t) (f t) (g t)).2
    rw [hq]
    field_simp
  have h := (hnum.div hden hp.ne').const_add A
  rw [zero_div, add_zero] at h
  apply h.congr'
  filter_upwards [hpos, hb.eventually (eventually_gt_atTop 0)] with t hd ht
  change A + ((y t ^ 2 - x t*z t - A*d t) / b t) / (d t / b t) =
    (y t ^ 2 - x t*z t) / d t
  field_simp
  ring

/-- Direct form with a real exponent. The three-reading formula itself does
not use the values of B or α. -/
theorem three_readings {L : ℝ → ℝ} {B α A : ℝ} (hB : 0 < B) (ha : 0 < α)
    (hL : Tendsto (fun t : ℝ => A + L t - B * t^α) atTop (𝓝 0)) :
    (∀ᶠ t : ℝ in atTop, 0 < L t - 2*L (2*t) + L (4*t)) ∧
      Tendsto (fun t : ℝ => estimate (L t) (L (2*t)) (L (4*t))) atTop (𝓝 A) := by
  let b := fun t : ℝ => B * t ^ α
  let r := (2:ℝ) ^ α
  let e := fun t : ℝ => L t - (b t - A)
  let f := fun t : ℝ => L (2*t) - (r*b t - A)
  let g := fun t : ℝ => L (4*t) - (r^2*b t - A)
  have hb : Tendsto b atTop atTop := (tendsto_rpow_atTop ha).const_mul_atTop hB
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) ha
  have he : Tendsto e atTop (𝓝 0) := by
    apply hL.congr'
    refine Eventually.of_forall fun t => ?_
    unfold e b
    ring
  have hf : Tendsto f atTop (𝓝 0) := by
    apply (hL.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))).congr'
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [Function.comp_apply, id_eq, f, b, r, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht.le]
    ring
  have hg : Tendsto g atTop (𝓝 0) := by
    apply (hL.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 4))).congr'
    filter_upwards [eventually_gt_atTop 0] with t ht
    have h4 : (4:ℝ)^α = r^2 := by
      rw [show (4:ℝ) = 2*2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
      exact (sq r).symm
    simp only [Function.comp_apply, id_eq, g, b,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) ht.le, h4]
    ring
  simpa only [e, f, g, add_sub_cancel] using estimate_limit (A := A) hr hb he hf hg



/-- The displayed three-reading quotient, equal to the determinant form
when its denominator does not vanish. -/
def quotient (x y z : ℝ) : ℝ := (y - x)^2 / (z - 2*y + x) - x

theorem quotient_eq {x y z : ℝ} (h : 0 < x - 2*y + z) :
    quotient x y z = estimate x y z := by
  unfold quotient estimate
  rw [show z - 2*y + x = x - 2*y + z by ring]
  apply (eq_div_iff h.ne').mpr
  rw [sub_mul, div_mul_cancel₀ _ h.ne']
  ring

theorem quotient_limit {L : ℝ → ℝ} {B α A : ℝ} (hB : 0 < B) (ha : 0 < α)
    (hL : Tendsto (fun t : ℝ => A + L t - B * t^α) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ => quotient (L t) (L (2*t)) (L (4*t))) atTop (𝓝 A) := by
  obtain ⟨hp, hlim⟩ := three_readings hB ha hL
  apply hlim.congr'
  filter_upwards [hp] with t ht
  exact (quotient_eq ht).symm

/-- Exact signed relative error, scaled by the first residual. -/
theorem bias_identity {A b r e f g : ℝ} (hb : 0 < b) (he : 0 < e)
    (hd : 0 < (b - A + e) - 2*(r*b - A + f) + (r^2*b - A + g)) :
    (A - quotient (b - A + e) (r*b - A + f) (r^2*b - A + g)) / e =
      (r^2 + g/e - 2*r*(f/e) + (g - f*(f/e))/b) /
        ((r - 1)^2 + (e - 2*f + g)/b) := by
  rw [quotient_eq hd]
  have hden : (r - 1)^2 + (e - 2*f + g)/b =
      ((b - A + e) - 2*(r*b - A + f) + (r^2*b - A + g))/b := by
    rw [(cancellation A b r e f g).1]
    field_simp
  rw [hden]
  unfold estimate
  apply (eq_div_iff (div_ne_zero hd.ne' hb.ne')).mpr
  rw [div_mul_div_comm, sub_mul, div_mul_cancel₀ _ hd.ne']
  field_simp
  ring

/-- Asymptotic bias when each successive residual is negligible relative
to the first. Positivity of the first residual yields an eventual lower estimate. -/
theorem bias_limit {ι : Type*} {l : Filter ι}
    {b e f g : ι → ℝ} {r A : ℝ} (hr : 1 < r) (hb : Tendsto b l atTop)
    (he : Tendsto e l (𝓝 0)) (hf : Tendsto f l (𝓝 0)) (hg : Tendsto g l (𝓝 0))
    (hp : ∀ᶠ t in l, 0 < e t) (hfe : Tendsto (fun t => f t / e t) l (𝓝 0))
    (hge : Tendsto (fun t => g t / e t) l (𝓝 0)) :
    let x := fun t => b t - A + e t
    let y := fun t => r * b t - A + f t
    let z := fun t => r^2 * b t - A + g t
    let Q := fun t => quotient (x t) (y t) (z t)
    Tendsto (fun t => (A - Q t) / e t) l (𝓝 (r^2 / (r-1)^2)) ∧
      (∀ᶠ t in l, Q t < A) := by
  intro x y z Q
  have hd := (estimate_limit (A := A) hr hb he hf hg).1
  have hnum := ((hge.const_add (r^2)).sub (hfe.const_mul (2*r))).add
    ((hg.sub (hf.mul hfe)).div_atTop hb)
  have hden := (((he.sub (hf.const_mul 2)).add hg).div_atTop hb).const_add ((r-1)^2)
  simp only [add_zero, mul_zero, sub_zero] at hnum hden
  have hres : Tendsto (fun t => (A - Q t) / e t) l (𝓝 (r^2 / (r-1)^2)) := by
    apply (hnum.div hden (sq_pos_of_pos (sub_pos.mpr hr)).ne').congr'
    filter_upwards [hb.eventually (eventually_gt_atTop 0), hp, hd] with t hb' he' hd'
    exact (bias_identity (A := A) (r := r) (f := f t) (g := g t) hb' he' hd').symm
  refine ⟨hres, ?_⟩
  have hconst : 0 < r^2 / (r-1)^2 :=
    div_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (sub_pos.mpr hr))
  filter_upwards [hres.eventually (lt_mem_nhds hconst), hp] with t h ht
  have h' := (lt_div_iff₀ ht).mp h
  linarith


/-! ## Deducing the estimator bias from a mass gap -/

theorem decay_to_zero {E : ℝ → ℝ} {κ m : ℝ} (hk : 0 < κ) (hm : 0 < m)
    (hp : ∀ᶠ t in atTop, 0 < E t)
    (hE : Tendsto (fun t => -Real.log (E t) / t^κ) atTop (𝓝 m)) :
    Tendsto E atTop (𝓝 0) := by
  have h : Tendsto (fun t => -Real.log (E t)) atTop atTop :=
    Tendsto.num (tendsto_rpow_atTop hk) hm hE
  apply (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).congr'
  filter_upwards [hp] with t ht
  simp only [Function.comp_apply, neg_neg, Real.exp_log ht]

theorem decay_ratio {E : ℝ → ℝ} {κ m a : ℝ} (hk : 0 < κ) (hm : 0 < m)
    (ha : 1 < a) (hp : ∀ᶠ t in atTop, 0 < E t)
    (hE : Tendsto (fun t => -Real.log (E t) / t^κ) atTop (𝓝 m)) :
    Tendsto (fun t => E (a*t) / E t) atTop (𝓝 0) := by
  have ha' : 0 < a := by linarith
  have hs : Tendsto (fun t : ℝ => a*t) atTop atTop := tendsto_id.const_mul_atTop ha'
  have hd : 0 < a^κ*m - m := by
    linarith [mul_lt_mul_of_pos_right (Real.one_lt_rpow ha hk) hm]
  apply decay_to_zero hk hd
  · filter_upwards [hp, hs.eventually hp] with t ht hpt
    exact div_pos hpt ht
  · apply (((hE.comp hs).const_mul (a^κ)).sub hE).congr'
    filter_upwards [hp, hs.eventually hp, eventually_gt_atTop 0] with t ht hpt ht'
    change a^κ * (-Real.log (E (a*t)) / (a*t)^κ) - (-Real.log (E t) / t^κ) =
      -Real.log (E (a*t) / E t) / t^κ
    rw [Real.log_div hpt.ne' ht.ne', Real.mul_rpow ha'.le ht'.le]
    have hpow := Real.rpow_pos_of_pos ha' κ
    field_simp
    ring

theorem same_decay {E D : ℝ → ℝ} {κ m c : ℝ} (hk : 0 < κ) (hc : 0 < c)
    (hp : ∀ᶠ t in atTop, 0 < E t)
    (hE : Tendsto (fun t => -Real.log (E t) / t^κ) atTop (𝓝 m))
    (hr : Tendsto (fun t => D t / E t) atTop (𝓝 c)) :
    Tendsto (fun t => -Real.log (D t) / t^κ) atTop (𝓝 m) := by
  have hh := hE.sub ((hr.log hc.ne').div_atTop (tendsto_rpow_atTop hk))
  rw [sub_zero] at hh
  apply hh.congr'
  filter_upwards [hp, hr.eventually (lt_mem_nhds hc)] with t ht ht'
  have hd : 0 < D t := by simpa using (lt_div_iff₀ ht).mp ht'
  simp only [Real.log_div hd.ne' ht.ne']
  ring

/-- The displayed three-reading formula under a positive logarithmic decay
rate for the residual. This gives the leading bias, its sign and its rate. -/
theorem quotient_bias {L E : ℝ → ℝ} {B α A κ m : ℝ}
    (hB : 0 < B) (ha : 0 < α) (hk : 0 < κ) (hm : 0 < m)
    (hL : ∀ t > 0, L t = B * t^α - A + E t)
    (hp : ∀ᶠ t in atTop, 0 < E t)
    (hE : Tendsto (fun t => -Real.log (E t) / t^κ) atTop (𝓝 m)) :
    let q := (2:ℝ)^α
    let Q := fun t => quotient (L t) (L (2*t)) (L (4*t))
    Tendsto (fun t => (A - Q t) / E t) atTop (𝓝 (q^2 / (q-1)^2)) ∧
      (∀ᶠ t in atTop, Q t < A) ∧
      Tendsto (fun t => -Real.log (A - Q t) / t^κ) atTop (𝓝 m) := by
  intro q Q
  let b := fun t : ℝ => B * t^α
  let Q' := fun t =>
    quotient (b t - A + E t) (q*b t - A + E (2*t)) (q^2*b t - A + E (4*t))
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) ha
  have hb : Tendsto b atTop atTop := (tendsto_rpow_atTop ha).const_mul_atTop hB
  have h0 := decay_to_zero hk hm hp hE
  have h2 : Tendsto (fun t : ℝ => 2*t) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have h4 : Tendsto (fun t : ℝ => 4*t) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 4)
  obtain ⟨hr, hs⟩ := bias_limit (A := A) hq hb h0 (h0.comp h2) (h0.comp h4) hp
    (decay_ratio hk hm (by norm_num : (1:ℝ) < 2) hp hE)
    (decay_ratio hk hm (by norm_num : (1:ℝ) < 4) hp hE)
  have heq : Q =ᶠ[atTop] Q' := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hpow : (4:ℝ)^α = q^2 := by
      rw [show (4:ℝ) = 2*2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
      exact (sq q).symm
    unfold Q Q' b
    rw [hL t ht, hL (2*t) (by positivity), hL (4*t) (by positivity),
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht.le,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) ht.le, hpow]
    unfold q
    ring_nf
  have hratio : Tendsto (fun t => (A - Q t) / E t) atTop (𝓝 (q^2 / (q-1)^2)) := by
    apply hr.congr'
    filter_upwards [heq] with t ht
    rw [ht]
    rfl
  have hconst : 0 < q^2 / (q-1)^2 :=
    div_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (sub_pos.mpr hq))
  refine ⟨hratio, ?_, same_decay (D := fun t => A - Q t) hk hconst hp hE hratio⟩
  filter_upwards [heq, hs] with t ht ht'
  rw [ht]
  exact ht'

/-! ## The Mellin prefactor

The factor u sin(π u/2)/π cancels a simple pole −A/u. The remainder need
only be bounded in a punctured neighbourhood of zero. The derivative here
is a complex derivative.
-/

def regularized (A : ℂ) (R : ℂ → ℂ) (u : ℂ) : ℂ :=
  Complex.sin (Real.pi * u / 2) / Real.pi * (u * R u - A)

theorem regularized_zero (A : ℂ) (R : ℂ → ℂ) : regularized A R 0 = 0 := by
  simp [regularized]

theorem remove_pole (A : ℂ) (R : ℂ → ℂ) {u : ℂ} (hu : u ≠ 0) :
    u * Complex.sin (Real.pi * u / 2) / Real.pi * (-A / u + R u) =
      regularized A R u := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  unfold regularized
  field_simp
  ring

theorem regularized_derivative (A : ℂ) (R : ℂ → ℂ) {M : ℝ}
    (hR : ∀ᶠ u : ℂ in 𝓝[≠] 0, ‖R u‖ ≤ M) :
    HasDerivAt (regularized A R) (-A / 2) 0 := by
  let p := (Real.pi : ℂ)
  have hp : p ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  let s := fun u : ℂ => Complex.sin (p * u / 2) / p
  have hs : HasDerivAt s (1/2) 0 := by
    have h := (((hasDerivAt_id' (0:ℂ)).const_mul p).div_const 2).csin.div_const p
    simp only [mul_zero, zero_div, Complex.cos_zero, one_mul, mul_one] at h
    rw [show p / 2 / p = 1 / 2 by field_simp] at h
    exact h
  have hid : Tendsto (fun u : ℂ => u) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hz : Tendsto (fun u => u * R u) (𝓝[≠] 0) (𝓝 0) :=
    hid.zero_mul_isBoundedUnder_le (g := R) ⟨M, hR⟩
  have h := (hasDerivAt_iff_tendsto_slope.mp hs).mul (hz.sub_const A)
  rw [show (1:ℂ)/2 * (0 - A) = -A/2 by ring] at h
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply h.congr'
  refine Eventually.of_forall fun u => ?_
  change slope s 0 u * (u * R u - A) = slope (regularized A R) 0 u
  rw [slope_def_field, slope_def_field, regularized_zero]
  simp only [s, p, regularized, mul_zero, zero_div, Complex.sin_zero, sub_zero]
  ring

/-- If a continuous extension satisfies the local Mellin representation
off the origin, both its value and derivative at zero are forced. -/
theorem mellin_at_zero {Z R : ℂ → ℂ} {A : ℂ} {M : ℝ}
    (hZ : ContinuousAt Z 0)
    (hR : ∀ᶠ u : ℂ in 𝓝[≠] 0, ‖R u‖ ≤ M)
    (hrep : ∀ᶠ u : ℂ in 𝓝[≠] 0,
       Z u = u * Complex.sin (Real.pi * u / 2) / Real.pi * (-A / u + R u)) :
    Z 0 = 0 ∧ HasDerivAt Z (-A / 2) 0 := by
  have hd := regularized_derivative A R hR
  have heq : Z =ᶠ[𝓝[≠] 0] regularized A R := by
    filter_upwards [hrep, self_mem_nhdsWithin] with u hu hu0
    exact hu.trans (remove_pole A R hu0)
  have h0 : Z 0 = regularized A R 0 :=
    tendsto_nhds_unique (tendsto_nhdsWithin_of_tendsto_nhds hZ)
      ((tendsto_nhdsWithin_of_tendsto_nhds hd.continuousAt).congr' heq.symm)
  refine ⟨h0.trans (regularized_zero A R), ?_⟩
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (hasDerivAt_iff_tendsto_slope.mp hd).congr'
  filter_upwards [heq] with u hu
  rw [slope_def_field, slope_def_field, hu, h0]

/-- Rescaling every magnetic ordinate by the same positive number multiplies
the zeta function by exp(c u) for a real constant c. The derivative is unchanged,
even allowing a complex c. -/
theorem normalization_invariance {Z : ℂ → ℂ} {A : ℂ}
    (h0 : Z 0 = 0) (hd : HasDerivAt Z (-A / 2) 0) (c : ℂ) :
    HasDerivAt (fun u => Complex.exp (c*u) * Z u) (-A / 2) 0 := by
  have he := ((hasDerivAt_id' (0:ℂ)).const_mul c).cexp
  simpa only [h0, mul_zero, zero_add, Complex.exp_zero, one_mul] using! he.fun_mul hd

/-- The determinant relation, independent of magnetic normalization. -/
theorem determinant {Z R : ℂ → ℂ} {A : ℂ} {M : ℝ}
    (hZ : ContinuousAt Z 0)
    (hR : ∀ᶠ u : ℂ in 𝓝[≠] 0, ‖R u‖ ≤ M)
    (hrep : ∀ᶠ u : ℂ in 𝓝[≠] 0,
       Z u = u * Complex.sin (Real.pi * u / 2) / Real.pi * (-A / u + R u)) :
    A = -2 * deriv Z 0 ∧ ∀ c : ℂ, A = -2 * deriv (fun u => Complex.exp (c*u) * Z u) 0 := by
  obtain ⟨h0, hd⟩ := mellin_at_zero hZ hR hrep
  constructor
  · rw [hd.deriv]
    ring
  · intro c
    rw [(normalization_invariance h0 hd c).deriv]
    ring

end IsingMagnetic

#print axioms IsingMagnetic.cancellation
#print axioms IsingMagnetic.exact_power
#print axioms IsingMagnetic.estimate_limit
#print axioms IsingMagnetic.three_readings

#print axioms IsingMagnetic.regularized_zero
#print axioms IsingMagnetic.remove_pole
#print axioms IsingMagnetic.regularized_derivative
#print axioms IsingMagnetic.mellin_at_zero

#print axioms IsingMagnetic.quotient_eq
#print axioms IsingMagnetic.quotient_limit
#print axioms IsingMagnetic.bias_identity
#print axioms IsingMagnetic.bias_limit

#print axioms IsingMagnetic.decay_to_zero
#print axioms IsingMagnetic.decay_ratio
#print axioms IsingMagnetic.same_decay
#print axioms IsingMagnetic.quotient_bias

#print axioms IsingMagnetic.normalization_invariance
#print axioms IsingMagnetic.determinant
