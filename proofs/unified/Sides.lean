import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Successive side doublings and the threefold winding correction

The input rows are log partition functions, with the first, second, then
third side doubled. No Gibbs estimate is implicit in this representation.
The final assertions require additive estimates comparing winding savings
in different geometries. Equal exponential rates alone do not suffice.
-/

open Filter Topology Asymptotics
noncomputable section

namespace IsingSides

structure Rows where
  z111 : ℝ
  z211 : ℝ
  z221 : ℝ
  z222 : ℝ

namespace Rows

def W1 (z : Rows) : ℝ := z.z111 - z.z211 / 2
def W2 (z : Rows) : ℝ := z.z211 - z.z221 / 2
def W3 (z : Rows) : ℝ := z.z221 - z.z222 / 2
def pressure (z : Rows) (n : ℝ) : ℝ := z.z111 / n^3
def corrected (z : Rows) (n : ℝ) : ℝ := z.pressure n - 3 * z.W1 / n^3
def excess (z : Rows) (n p : ℝ) : ℝ := z.z111 - n^3 * p
def outer (z : Rows) (n p : ℝ) : ℝ := z.z222 - (2*n)^3 * p

theorem telescope (z : Rows) (n p : ℝ) :
    z.excess n p = z.W1 + z.W2 / 2 + z.W3 / 4 + z.outer n p / 8 := by
  unfold excess W1 W2 W3 outer
  ring

theorem volume_identity (z : Rows) {n : ℝ} (hn : 0 < n) (p : ℝ) :
    z.excess n p = n^3 * (z.pressure n - p) := by
  unfold excess pressure
  field_simp

theorem threefold (z : Rows) {n : ℝ} (hn : 0 < n) (p : ℝ) :
    z.corrected n - p = (n^3 * (z.pressure n - p) - 3 * z.W1) / n^3 := by
  unfold corrected
  field_simp
  ring

/-- Signed remainder, keeping the doubled cube's volume factor. -/
theorem remainder (z : Rows) (n p : ℝ) :
    z.excess n p - 3 * z.W1 =
      (z.W2/2 - z.W1) + (z.W3/4 - z.W1) + z.outer n p/8 := by
  rw [z.telescope]
  ring

theorem bound (z : Rows) {n p a b c : ℝ}
    (h2 : |z.W2/2 - z.W1| ≤ a) (h3 : |z.W3/4 - z.W1| ≤ b)
    (ho : |z.outer n p| ≤ c) :
    |z.excess n p - 3 * z.W1| ≤ a + b + c/8 := by
  rw [z.remainder]
  obtain ⟨hl, hu⟩ := abs_le.mp h2
  obtain ⟨hl', hu'⟩ := abs_le.mp h3
  obtain ⟨hl₀, hu₀⟩ := abs_le.mp ho
  rw [abs_le]
  constructor <;> linarith

/-- Error in pressure, including the factor inverse to the original volume. -/
theorem pressure_bound (z : Rows) {n p a b c : ℝ} (hn : 0 < n)
    (h2 : |z.W2/2 - z.W1| ≤ a) (h3 : |z.W3/4 - z.W1| ≤ b)
    (ho : |z.outer n p| ≤ c) :
    |z.corrected n - p| ≤ (a+b+c/8)/n^3 := by
  rw [z.threefold hn p, ← z.volume_identity hn p, abs_div,
    abs_of_pos (pow_pos hn 3)]
  exact div_le_div_of_nonneg_right (z.bound h2 h3 ho) (by positivity)

end Rows

variable {ι : Type*} {l : Filter ι} {z : ι → Rows} {n p : ι → ℝ}

/-- Uniform pointwise estimates on a common scale yield explicit big-O
bounds. Both n and the reference bulk pressure may vary along the limit. -/
theorem exponential_bound {m δ a b c : ℝ}
    (hn : Tendsto n l atTop)
    (h2 : ∀ᶠ i in l, |(z i).W2/2 - (z i).W1| ≤ a * Real.exp (-(m+δ)*n i))
    (h3 : ∀ᶠ i in l, |(z i).W3/4 - (z i).W1| ≤ b * Real.exp (-(m+δ)*n i))
    (ho : ∀ᶠ i in l, |(z i).outer (n i) (p i)| ≤ c * Real.exp (-(m+δ)*n i)) :
    ((fun i => (z i).excess (n i) (p i) - 3 * (z i).W1) =O[l]
      (fun i => Real.exp (-(m+δ)*n i))) ∧
    ((fun i => (z i).corrected (n i) - p i) =O[l]
      (fun i => Real.exp (-(m+δ)*n i)/(n i)^3)) := by
  constructor
  · apply IsBigO.of_bound (a+b+c/8)
    filter_upwards [h2,h3,ho] with i hi hj hk
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact ((z i).bound hi hj hk).trans_eq (by ring)
  · apply IsBigO.of_bound (a+b+c/8)
    filter_upwards [h2,h3,ho,hn.eventually (eventually_gt_atTop 0)] with i hi hj hk ht
    simp only [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) (pow_pos ht 3))]
    exact ((z i).pressure_bound ht hi hj hk).trans_eq (by ring)

/-- The three successive contributions are asymptotically equal when
both geometry differences and the remaining excess are negligible
compared with the first saving. -/
theorem ratio_of_relative_errors
    (hn : Tendsto n l atTop)
    (hp : ∀ᶠ i in l, 0 < (z i).W1)
    (h2 : Tendsto (fun i => ((z i).W2/2 - (z i).W1)/(z i).W1) l (𝓝 0))
    (h3 : Tendsto (fun i => ((z i).W3/4 - (z i).W1)/(z i).W1) l (𝓝 0))
    (ho : Tendsto (fun i => (z i).outer (n i) (p i)/(z i).W1) l (𝓝 0)) :
    Tendsto (fun i => (z i).W1 / ((n i)^3 * ((z i).pressure (n i) - p i))) l (𝓝 (1/3)) := by
  have h := (((h2.add h3).add (ho.div_const 8)).const_add 3)
  simp only [zero_div, add_zero] at h
  have hd : Tendsto (fun i => (n i)^3 * ((z i).pressure (n i) - p i) / (z i).W1)
      l (𝓝 3) := by
    apply h.congr'
    filter_upwards [hp,hn.eventually (eventually_gt_atTop 0)] with i hi ht
    rw [← (z i).volume_identity ht, (z i).telescope]
    field_simp
    ring
  simpa only [one_div, inv_div] using hd.inv₀ (by norm_num : (3:ℝ) ≠ 0)


/-- An exponential margin, however small, controls relative errors.
The leading quantity needs only an eventual lower bound. -/
theorem exponential_relative {u w : ι → ℝ} {m δ η a d : ℝ}
    (hn : Tendsto n l atTop) (hgap : η < δ) (hd : 0 < d)
    (hw : ∀ᶠ i in l, d * Real.exp (-(m+η)*n i) ≤ w i)
    (hu : ∀ᶠ i in l, |u i| ≤ a * Real.exp (-(m+δ)*n i)) :
    Tendsto (fun i => u i / w i) l (𝓝 0) := by
  have hs := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (hn.const_mul_atTop (sub_pos.mpr hgap))).const_mul (a/d)
  rw [mul_zero] at hs
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun i => abs_nonneg _) ?_ hs
  filter_upwards [hw,hu] with i hi hj
  have hp := mul_pos hd (Real.exp_pos (-(m+η)*n i))
  simp only [Function.comp_apply]
  rw [abs_div,abs_of_pos (hp.trans_le hi)]
  refine (div_le_div_of_nonneg_left (abs_nonneg _) hp hi).trans ?_
  refine (div_le_div_of_nonneg_right hj hp.le).trans_eq ?_
  rw [mul_div_mul_comm, ← Real.exp_sub]
  congr 2
  ring

/-- The required ratio from absolute estimates on the three errors.
For a leading logarithmic rate m one can take any η between zero and δ. -/
theorem ratio_of_exponential_bounds {m δ η a b c d : ℝ}
    (hn : Tendsto n l atTop) (hgap : η < δ) (hd : 0 < d)
    (hw : ∀ᶠ i in l, d * Real.exp (-(m+η)*n i) ≤ (z i).W1)
    (h2 : ∀ᶠ i in l, |(z i).W2/2 - (z i).W1| ≤ a * Real.exp (-(m+δ)*n i))
    (h3 : ∀ᶠ i in l, |(z i).W3/4 - (z i).W1| ≤ b * Real.exp (-(m+δ)*n i))
    (ho : ∀ᶠ i in l, |(z i).outer (n i) (p i)| ≤ c * Real.exp (-(m+δ)*n i)) :
    Tendsto (fun i => (z i).W1 / ((n i)^3 * ((z i).pressure (n i) - p i))) l (𝓝 (1/3)) := by
  refine ratio_of_relative_errors hn ?_ (exponential_relative hn hgap hd hw h2)
    (exponential_relative hn hgap hd hw h3) (exponential_relative hn hgap hd hw ho)
  filter_upwards [hw] with i hi
  exact (mul_pos hd (Real.exp_pos _)).trans_le hi

/-- The finite estimator in terms of the probability of an odd winding. -/
theorem winding_correction (z : Rows) (n : ℝ) {q : ℝ}
    (hq : 1 - q = Real.exp (-2 * z.W1)) :
    z.corrected n = z.pressure n + 3 * Real.log (1-q) / (2 * n^3) := by
  rw [hq,Real.log_exp]
  unfold Rows.corrected
  ring

/-- If the first saving is small, the odd-winding probability has twice
its leading coefficient. -/
theorem winding_ratio {w q r : ι → ℝ} {a : ℝ}
    (hpos : ∀ᶠ i in l, 0 < w i)
    (hq : ∀ᶠ i in l, 1 - q i = Real.exp (-2 * w i))
    (hw : Tendsto w l (𝓝 0))
    (hr : Tendsto (fun i => w i / r i) l (𝓝 a)) :
    Tendsto (fun i => q i / r i) l (𝓝 (2*a)) := by
  have h := ((hw.const_mul (-2)).rexp).const_mul 2
  simp only [mul_zero,Real.exp_zero,mul_one] at h
  have hq' : Tendsto (fun i => q i / w i) l (𝓝 2) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
    · filter_upwards [hpos,hq] with i hi he
      apply (le_div_iff₀ hi).mpr
      have h' := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * w i))
        (Real.exp_pos (-2 * w i)).le
      rw [← Real.exp_add, show 2 * w i + -2 * w i = 0 by ring, Real.exp_zero] at h'
      linarith
    · filter_upwards [hpos,hq] with i hi he
      apply (div_le_iff₀ hi).mpr
      linarith [Real.add_one_le_exp (-2 * w i)]
  apply (hq'.mul hr).congr'
  filter_upwards [hpos] with i hi
  rw [← mul_div_assoc, div_mul_cancel₀ _ hi.ne']


/-- With a positive logarithmic rate for the first saving, a strict
exponential improvement in the three errors gives both universal ratios. -/
theorem ratios_of_rate {m δ a b c : ℝ} {q : ι → ℝ}
    (hn : Tendsto n l atTop) (hm : 0 < m) (hδ : 0 < δ)
    (hp : ∀ᶠ i in l, 0 < (z i).W1)
    (hrate : Tendsto (fun i => -Real.log (z i).W1 / n i) l (𝓝 m))
    (hq : ∀ᶠ i in l, 1 - q i = Real.exp (-2 * (z i).W1))
    (h2 : ∀ᶠ i in l, |(z i).W2/2 - (z i).W1| ≤ a * Real.exp (-(m+δ)*n i))
    (h3 : ∀ᶠ i in l, |(z i).W3/4 - (z i).W1| ≤ b * Real.exp (-(m+δ)*n i))
    (ho : ∀ᶠ i in l, |(z i).outer (n i) (p i)| ≤ c * Real.exp (-(m+δ)*n i)) :
    let r := fun i => (n i)^3 * ((z i).pressure (n i) - p i)
    Tendsto (fun i => (z i).W1 / r i) l (𝓝 (1/3)) ∧
    Tendsto (fun i => q i / r i) l (𝓝 (2/3)) := by
  intro r
  have hl : ∀ᶠ i in l, 1 * Real.exp (-(m+δ/2)*n i) ≤ (z i).W1 := by
    filter_upwards [hp,hn.eventually (eventually_gt_atTop 0),
      hrate.eventually (gt_mem_nhds (show m < m + δ/2 by linarith))] with i hi ht hh
    rw [one_mul, ← Real.le_log_iff_exp_le hi]
    linarith [(div_lt_iff₀ ht).mp hh]
  have hlim : Tendsto (fun i => (z i).W1 / r i) l (𝓝 (1/3)) :=
    ratio_of_exponential_bounds hn (by linarith : δ/2 < δ) zero_lt_one hl h2 h3 ho
  have hw : Tendsto (fun i => (z i).W1) l (𝓝 0) := by
    have hl' : Tendsto (fun i => -Real.log (z i).W1) l atTop :=
      Tendsto.num hn hm hrate
    apply (Real.tendsto_exp_neg_atTop_nhds_zero.comp hl').congr'
    filter_upwards [hp] with i hi
    simp only [Function.comp_apply,neg_neg,Real.exp_log hi]
  refine ⟨hlim, ?_⟩
  rw [show (2:ℝ)/3 = 2*(1/3) by ring]
  exact winding_ratio hp hq hw hlim

end IsingSides

#print axioms IsingSides.Rows.telescope
#print axioms IsingSides.Rows.volume_identity
#print axioms IsingSides.Rows.threefold
#print axioms IsingSides.Rows.remainder
#print axioms IsingSides.Rows.bound
#print axioms IsingSides.Rows.pressure_bound
#print axioms IsingSides.exponential_bound
#print axioms IsingSides.ratio_of_relative_errors
#print axioms IsingSides.exponential_relative
#print axioms IsingSides.ratio_of_exponential_bounds
#print axioms IsingSides.winding_correction
#print axioms IsingSides.winding_ratio
#print axioms IsingSides.ratios_of_rate
