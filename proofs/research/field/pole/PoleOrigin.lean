import PoleLaw
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Even one vertical atom forces a simple zero. -/
noncomputable section
open Filter Metric Topology IsingBand WindingBand
namespace Pole
variable {X : Type*} {p : Law} {G : X → ℂ → ℂ} {χ : X → Offset → ℂ}
  {x : X}

theorem LawSeries.simple (H : LawSeries p G χ x) (h1 : G x 1 = 0)
    (hd : DifferentiableAt ℂ (G x) 1) : deriv (G x) 1 ≠ 0 := by
  have ht : Tendsto (fun a : ℝ => (a:ℂ)) (𝓝[<] 1) (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (Complex.continuous_ofReal.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio 1))
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact show (a:ℂ) ≠ 1 by exact_mod_cast (show a < 1 from ha).ne
  have hb : massAt p (1,0) ≤ ‖deriv (G x) 1‖ := by
    apply ge_of_tendsto (hd.hasDerivAt.tendsto_slope.comp ht).norm
    filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Iio 1))] with a ha ha'
    change a < 1 at ha
    have h := H.defect x (z := a) (by simp [mem_closedBall,abs_of_pos ha',ha.le]) (1,0)
    simp [phase,H.trivial] at h
    rw [Function.comp_apply,slope_def_field,h1,sub_zero,norm_div]
    simp only [
      ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr ha),neg_sub]
    exact (le_div_iff₀ (sub_pos.mpr ha)).mpr (h.trans (Complex.re_le_norm _))
  exact norm_pos_iff.mp (H.vertical.trans_le hb)

variable [TopologicalSpace X] {m : ℝ} {Ω : X → ℝ}

theorem LawSeries.origin (H : LawSeries p G χ x)
    (hm : Ω x = m) (hr : ∀ y, GoodDisk G y) (hn : ∀ y, G y 0 = 1)
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt (radial m Ω) y ∧ G y (radial m Ω y) = 0) :
    Origin m G Ω x := by
  have h : radial m Ω x = 1 := by simp [radial,hm]
  have h1 := hc.self_of_nhds.2
  rw [h] at h1
  have hd := (hr x 1 (by simp [mem_closedBall])).self_of_nhds.analytic.differentiableAt
  exact ⟨hm,hr,hn,⟨h,H.simple h1 hd,hc,fun _ hz he => (H.unique hz he).2⟩,
    fun _ hy _ hz he => hy (H.unique hz he).1⟩

end Pole
#print axioms Pole.LawSeries.simple
#print axioms Pole.LawSeries.origin
