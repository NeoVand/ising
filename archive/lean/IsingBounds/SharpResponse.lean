import IsingBounds.UniformMag
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Slope

/-!
# Pressure error bounded by a single weak-field magnetization

A supporting line in the physical field is integrated against the derivative
of the filter width. The normalized measure has mean field log(2)/n. The
finite-volume field concavity hypothesis is explicit throughout.
-/

noncomputable section
open Set Filter Topology
namespace IsingBounds.Sharp

private def primitive (n : ℕ) (A B t : ℝ) :=
  width n t * (A + B * (-Real.log t / 2)) + B / (n:ℝ)^2 * Real.log (1+t^n)

private lemma primitive_cont {n : ℕ} (hn : 0 < n) (A B : ℝ) :
    ContinuousOn (primitive n A B) (Icc 0 1) := by
  have he : primitive n A B = fun t =>
      (2*t^n*A - B*t^(n-1)*(t*Real.log t)) / ((n:ℝ)*(1+t^n))
        + B/(n:ℝ)^2 * Real.log (1+t^n) := by
    ext t
    unfold primitive width
    rw [div_mul_eq_mul_div]
    congr 2
    rw [show B*t^(n-1)*(t*Real.log t) = B*t^n*Real.log t by
      rw [← mul_assoc, mul_assoc B, pow_sub_one_mul hn.ne']]
    ring
  rw [he]
  let k := fun t : ℝ => t*Real.log t
  have hk : Continuous k := Real.continuous_mul_log
  change ContinuousOn (fun t : ℝ => (2*t^n*A - B*t^(n-1)*k t) / ((n:ℝ)*(1+t^n))
        + B/(n:ℝ)^2 * Real.log (1+t^n)) (Icc 0 1)
  have hA : Continuous (fun t : ℝ => 2*t^n*A) := by fun_prop
  have hB : Continuous (fun t : ℝ => B*t^(n-1)) := by fun_prop
  have hc : Continuous (fun t : ℝ => 1+t^n) := by fun_prop
  have hlog : ContinuousOn (fun t : ℝ => Real.log (1+t^n)) (Icc 0 1) :=
    hc.continuousOn.log (by intro t ht; have ht' := ht.1; positivity)
  refine ContinuousOn.add ?_ (continuousOn_const.mul hlog)
  refine (hA.sub (hB.mul hk)).continuousOn.div (continuousOn_const.mul hc.continuousOn) ?_
  intro t ht
  have ht' := ht.1
  positivity

private lemma primitive_deriv {n : ℕ} (hn : 0 < n) (A B : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (primitive n A B)
      ((A+B*(-Real.log t/2)) * (4*t^n/(1+t^n)^2) / (2*t)) t := by
  have hl := (((Real.hasDerivAt_log ht.ne').neg.div_const 2).const_mul B).const_add A
  have he := (((hasDerivAt_pow n t).const_add 1).log
    (by dsimp; positivity)).const_mul (B/(n:ℝ)^2)
  have h := ((width_hasDerivAt n hn t ht).mul hl).add he
  unfold primitive
  convert h using 1
  rw [Pi.neg_apply, show t^(n-1) = t^n / t from (eq_div_iff ht.ne').2 (pow_sub_one_mul hn.ne' t)]
  unfold width
  field_simp
  ring

/-- Integrate the pointwise loss under an affine majorant in the physical
field. The upper endpoint is arbitrary, including the zero-field limit. -/
theorem response_affine_field (b : Box) {n : ℕ} (hn : 0 < n) {A B : ℝ}
    (hM : ∀ t ∈ Ioo (0:ℝ) 1, b.M t ≤ A + B * (-Real.log t / 2))
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    upper b.G n r - b.p r ≤
      width n r * (A+B*(-Real.log r/2)) + B/(n:ℝ)^2 * Real.log (1+r^n) := by
  let loss := upper b.G n - b.p
  let d := fun t : ℝ => (b.M t - filt b.G n t) / (2*t)
  have hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt loss (d t) t := by
    intro t ht
    have h := (upper_hasDerivAt b.G n hn t ht.1).sub (b.p_deriv t ht)
    rw [div_sub_div_same, show 1 - filt b.G n t - (1 - b.M t) = b.M t - filt b.G n t
      by ring] at h
    exact h
  have hm : MonotoneOn (primitive n A B - loss) (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t => (A+B*(-Real.log t/2)) * (4*t^n/(1+t^n)^2) / (2*t) - d t)
      (convex_Icc _ _) ((primitive_cont hn A B).sub ((upper_continuousOn _ _).sub b.p_cont))
    · rw [interior_Icc]
      exact fun t ht => ((primitive_deriv hn A B ht.1).sub (hd t ht)).hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      have ht0 := ht.1
      have h : b.M t - filt b.G n t ≤ b.M t * (4*t^n/(1+t^n)^2) :=
        (filt_bounds_relative b.w b.angle b.w_nonneg b.w_sum n hn t ht.1 ht.2).2
      exact sub_nonneg.mpr (div_le_div_of_nonneg_right
        (h.trans (mul_le_mul_of_nonneg_right (hM t ht) (by positivity))) (by positivity))
  have h := hm (left_mem_Icc.mpr zero_le_one) hr hr.1
  have hz : (primitive n A B - loss) 0 = 0 := by
    simp [primitive, width, zero_pow hn.ne', loss, upper, b.p_zero]
  rw [hz] at h
  exact sub_nonneg.mp h

/-- The zero-field estimate uses the exact first moment of the error kernel. -/
theorem response_affine (b : Box) {n : ℕ} (hn : 0 < n) {A B : ℝ}
    (hM : ∀ t ∈ Ioo (0:ℝ) 1, b.M t ≤ A + B * (-Real.log t / 2)) :
    (n:ℝ) * (upper b.G n 1 - b.p 1) ≤ A + B * Real.log 2 / n := by
  have h := response_affine_field b hn hM (right_mem_Icc.mpr zero_le_one)
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)).trans_eq ?_
  rw [width, one_pow, Real.log_one, one_add_one_eq_two]
  field_simp
  ring

/-- Evaluate a supporting line at its point of contact. Magnetization in a box
takes fugacity as input, so the physical field h is passed as exp(-2h). -/
theorem response_tangent (b : Box) {n : ℕ} (hn : 0 < n) {B : ℝ}
    (hM : ∀ t ∈ Ioo (0:ℝ) 1, b.M t ≤
      b.M (Real.exp (-2*(Real.log 2/n))) + B * (-Real.log t / 2 - Real.log 2/n)) :
    (n:ℝ) * (upper b.G n 1 - b.p 1) ≤ b.M (Real.exp (-2*(Real.log 2/n))) := by
  have h := response_affine b hn
    (A := b.M (Real.exp (-2*(Real.log 2/n))) - B * Real.log 2/n)
    (B := B) (by intro t ht; exact (hM t ht).trans_eq (by ring))
  rwa [sub_add_cancel] at h

/-- Every concave function has a supporting line at each positive interior point.
The slope is the supremum of the right secants. -/
private theorem support {f : ℝ → ℝ} (hc : ConcaveOn ℝ (Ioi 0) f) {y : ℝ} (hy : 0 < y) :
    ∃ B : ℝ, ∀ x : ℝ, 0 < x → f x ≤ f y + B * (x - y) := by
  let S := (fun z => (f z-f y)/(z-y)) '' Ioi y
  have hne : S.Nonempty := (show (Ioi y).Nonempty from nonempty_Ioi).image _
  have hb : ∀ x : ℝ, 0 < x → x < y → ∀ s ∈ S, s ≤ (f y - f x)/(y-x) := by
    rintro x hx hxy _ ⟨z, hyz, rfl⟩
    exact hc.slope_anti_adjacent hx (lt_trans hy hyz) hxy hyz
  have hbb : BddAbove S := ⟨_, hb (y/2) (by linarith) (by linarith)⟩
  refine ⟨sSup S, fun x hx => ?_⟩
  rcases lt_trichotomy x y with hxy|hxy|hxy
  · have h := (le_div_iff₀ (sub_pos.mpr hxy)).mp (csSup_le hne (hb x hx hxy))
    linarith
  · simp [hxy]
  · have h : (f x-f y)/(x-y) ≤ sSup S := le_csSup hbb ⟨x, hxy, rfl⟩
    linarith [(div_le_iff₀ (sub_pos.mpr hxy)).mp h]

/-- Physical version with the GHS concavity assumption alone. -/
theorem response_concave (b : Box) {n : ℕ} (hn : 0 < n)
    (hc : ConcaveOn ℝ (Ioi 0) (fun h => b.M (Real.exp (-2*h)))) :
    (n:ℝ) * (upper b.G n 1 - b.p 1) ≤ b.M (Real.exp (-2*(Real.log 2/n))) := by
  have hy : 0 < Real.log 2 / (n:ℝ) :=
    div_pos (Real.log_pos (by norm_num)) (by positivity)
  obtain ⟨B,hB⟩ := support hc hy
  apply response_tangent b hn (B := B)
  intro t ht
  have h := hB (-Real.log t / 2)
    (div_pos (neg_pos.mpr (Real.log_neg ht.1 ht.2)) (by norm_num))
  rw [show -2 * (-Real.log t / 2) = Real.log t by ring, Real.exp_log ht.1] at h
  exact h


/-- The same estimate survives the thermodynamic limit at fixed order. -/
theorem response_bulk {b : ℕ → Box} {G : ℕ → ℝ} (s : Stable b G)
    {n : ℕ} (hn : 0 < n)
    (hc : ∀ L, ConcaveOn ℝ (Ioi 0) (fun h => (b L).M (Real.exp (-2*h))))
    {p : ℝ} (hp : Tendsto (fun L => (b L).p 1) atTop (𝓝 p)) :
    (n:ℝ) * (upper G n 1 - p) ≤ bulkMag G (Real.exp (-2*(Real.log 2/n))) := by
  have hy : 0 < Real.log 2 / (n:ℝ) :=
    div_pos (Real.log_pos (by norm_num)) (by positivity)
  have ht : Real.exp (-2*(Real.log 2/n)) ∈ Ioo (0:ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  refine le_of_tendsto_of_tendsto ((hp.const_sub _).const_mul (n:ℝ)) (s.magLimit ht) ?_
  filter_upwards [s.stablePrefix n] with L he
  rw [← upper_congr he]
  exact response_concave (b L) hn (hc L)

end IsingBounds.Sharp
