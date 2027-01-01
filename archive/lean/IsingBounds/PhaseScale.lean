import IsingBounds.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.FloorPow

/-!
# Dyadic sampling and logarithmic exponents

A monotone positive function has a logarithmic exponent at zero iff it
has that exponent on a sequence of fields comparable to the dyadic ones.
No assumption of regular variation is needed.
-/
noncomputable section
open Filter Topology Real
namespace IsingBounds.Scale

def time (h : ℝ) : ℝ := -Real.log h
def d (k : ℕ) : ℝ := k * Real.log 2

theorem log_two : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem d_top : Tendsto d atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const log_two

theorem time_top : Tendsto time (𝓝[>] 0) atTop :=
  tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

/-- Quotients with diverging denominator are unchanged by bounded additive errors. -/
theorem ratio {ι : Type*} {l : Filter ι} {f g : ι → ℝ} (hg : Tendsto g l atTop)
    (C : ℝ) (hc : ∀ᶠ i in l, g i - C ≤ f i ∧ f i ≤ g i + C) :
    Tendsto (fun i => f i / g i) l (𝓝 1) := by
  have hl : Tendsto (fun i => 1 - C/g i) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hg.const_div_atTop C)
  have hu : Tendsto (fun i => 1 + C/g i) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (hg.const_div_atTop C)
  refine hl.squeeze' hu ?_ ?_
  · filter_upwards [hc, hg.eventually (eventually_gt_atTop 0)] with i hi hg'
    rw [one_sub_div (ne_of_gt hg')]
    exact div_le_div_of_nonneg_right hi.1 (le_of_lt hg')
  · filter_upwards [hc, hg.eventually (eventually_gt_atTop 0)] with i hi hg'
    rw [one_add_div (ne_of_gt hg')]
    exact div_le_div_of_nonneg_right hi.2 (le_of_lt hg')

def index (h : ℝ) : ℕ := ⌊time h / Real.log 2 - 1⌋₊

theorem index_top : Tendsto index (𝓝[>] 0) atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_atTop_add_const_right _ (-1)
    (time_top.atTop_div_const log_two))

theorem index_bounds :
    ∀ᶠ h in 𝓝[>] (0:ℝ), d (index h) ≤ time h - Real.log 2 ∧
      time h - 2*Real.log 2 ≤ d (index h) := by
  filter_upwards [(time_top.atTop_div_const log_two).eventually (eventually_ge_atTop 1)] with h hh
  have h₁ : 1 ≤ time h / Real.log 2 := hh
  have h₂ := Nat.floor_le (sub_nonneg.mpr h₁)
  have h₃ := Nat.lt_floor_add_one (time h / Real.log 2 - 1)
  have ha := mul_le_mul_of_nonneg_right h₂ log_two.le
  have hb := mul_le_mul_of_nonneg_right h₃.le log_two.le
  rw [sub_mul, div_mul_cancel₀ _ log_two.ne'] at ha hb
  unfold d index
  constructor <;> linarith

theorem d_shift (k : ℕ) : d (k+3) = d k + 3 * Real.log 2 := by
  unfold d
  push_cast
  ring

theorem index_ratio : Tendsto (fun h => d (index h) / time h) (𝓝[>] 0) (𝓝 1) := by
  apply ratio time_top (2*Real.log 2)
  filter_upwards [index_bounds] with h hh
  constructor <;> linarith [log_two]

theorem index_ratio_shift :
    Tendsto (fun h => d (index h + 3) / time h) (𝓝[>] 0) (𝓝 1) := by
  apply ratio time_top (3*Real.log 2)
  filter_upwards [index_bounds] with h hh
  rw [d_shift]
  constructor <;> linarith [log_two]

/-- Reduced field whose fugacity is `(n-1)/(n+1)`. -/
def scale (n : ℝ) := Real.log ((n+1)/(n-1)) / 2

theorem scale_fugacity {n : ℝ} (hn : 1 < n) :
    Real.exp (-2 * scale n) = (n-1)/(n+1) := by
  have hp : 0 < (n+1)/(n-1) := div_pos (by linarith) (by linarith)
  rw [scale, show -2 * (log ((n+1)/(n-1))/2) = -log ((n+1)/(n-1)) by ring,
    Real.exp_neg, Real.exp_log hp, inv_div]

theorem scale_bounds {n : ℝ} (hn : 2 ≤ n) :
    1/(2*n) ≤ scale n ∧ scale n ≤ 2/n := by
  have h₁ : 0 < n-1 := by linarith
  have h₂ : 0 < n+1 := by linarith
  have hp : 0 < n := by linarith
  have hu := Real.log_le_sub_one_of_pos (div_pos h₂ h₁)
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr (div_pos h₂ h₁))
  rw [Real.log_inv, inv_div] at hl
  unfold scale
  constructor
  · have hm : 1/(2*n) ≤ (1 - (n-1)/(n+1))/2 := by
      field_simp
      nlinarith
    linarith
  · have hm : ((n+1)/(n-1)-1)/2 ≤ 2/n := by
      field_simp
      nlinarith
    linarith

def sample (k : ℕ) : ℝ := scale ((2:ℝ)^k)

theorem sample_props {k : ℕ} (hk : 1 ≤ k) :
    0 < sample k ∧ d k - Real.log 2 ≤ time (sample k) ∧
      time (sample k) ≤ d k + Real.log 2 := by
  have hk' : 2 ≤ (2:ℝ)^k := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hk
  obtain ⟨hl, hu⟩ := scale_bounds hk'
  have hp : 0 < sample k := lt_of_lt_of_le (by positivity) hl
  have h₁ := log_le_log hp hu
  have h₂ := log_le_log (by positivity) hl
  rw [Real.log_div (by norm_num) (by positivity), Real.log_pow] at h₁
  rw [Real.log_div (by norm_num) (by positivity), Real.log_one,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h₂
  unfold time d sample at *
  exact ⟨hp, by linarith, by linarith⟩

theorem sample_tendsto : Tendsto sample atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨squeeze_zero' ?_ ?_
    ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).const_div_atTop 2), ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact (sample_props hk).1.le
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact (scale_bounds (n := 2^k)
      (by simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hk)).2
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact (sample_props hk).1

theorem sample_ratio : Tendsto (fun k => time (sample k)/d k) atTop (𝓝 1) := by
  apply ratio d_top (Real.log 2)
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (sample_props hk).2

private theorem sample_order :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h ∧ 0 < sample (index h + 3) ∧
      sample (index h + 3) ≤ h ∧ h ≤ sample (index h) := by
  filter_upwards [index_top.eventually (eventually_ge_atTop 1),
    index_bounds, self_mem_nhdsWithin] with h hk hb hh
  have h₁ := sample_props (k:=index h) hk
  have h₂ := sample_props (k:=index h + 3) (by omega)
  have h₃ : time (sample (index h)) ≤ time h := by linarith
  have h₄ : time h ≤ time (sample (index h+3)) := by
    rw [d_shift] at h₂
    linarith
  exact ⟨hh, h₂.1, (Real.log_le_log_iff h₂.1 hh).mp (neg_le_neg_iff.mp h₄),
    (Real.log_le_log_iff hh h₁.1).mp (neg_le_neg_iff.mp h₃)⟩

theorem sampled_iff {A : ℝ → ℝ} (hm : AntitoneOn A (Set.Ioi (0:ℝ))) (a : ℝ) :
    Tendsto (fun h => A h / time h) (𝓝[>] 0) (𝓝 a) ↔
    Tendsto (fun k => A (sample k) / d k) atTop (𝓝 a) := by
  constructor
  · intro h
    have hl := (h.comp sample_tendsto).mul sample_ratio
    rw [mul_one] at hl
    apply hl.congr'
    filter_upwards [(time_top.comp sample_tendsto).eventually (eventually_gt_atTop 0)] with k hk
    exact div_mul_div_cancel₀ (show time (sample k) ≠ 0 from ne_of_gt hk)
  · intro h
    have hl := (h.comp index_top).mul index_ratio
    have hu := (h.comp ((tendsto_add_atTop_nat 3).comp index_top)).mul index_ratio_shift
    rw [mul_one] at hl hu
    refine hl.squeeze' hu ?_ ?_
    · filter_upwards [sample_order, time_top.eventually (eventually_gt_atTop 0),
        (d_top.comp index_top).eventually (eventually_gt_atTop 0)] with s hs hpos hd
      simp only [Function.comp_apply]
      rw [div_mul_div_cancel₀ (show d (index s) ≠ 0 from ne_of_gt hd)]
      exact div_le_div_of_nonneg_right
        (hm hs.1 (hs.1.trans_le hs.2.2.2) hs.2.2.2) (le_of_lt hpos)
    · filter_upwards [sample_order, time_top.eventually (eventually_gt_atTop 0),
        (d_top.comp ((tendsto_add_atTop_nat 3).comp index_top)).eventually
          (eventually_gt_atTop 0)] with s hs hpos hd
      simp only [Function.comp_apply]
      rw [div_mul_div_cancel₀ (show d (index s+3) ≠ 0 from ne_of_gt hd)]
      exact div_le_div_of_nonneg_right (hm hs.2.1 hs.1 hs.2.2.1) (le_of_lt hpos)

end IsingBounds.Scale
