import IsingBounds.PhaseScale
import IsingBounds.Response

/-! # Magnetic exponent versus growth of the dyadic response
The physical field is h, the fugacity is exp(-2h). The comparison
below is an equivalence and does not assume a power-law asymptotic.
-/
noncomputable section
open Filter Topology
namespace IsingBounds

def fieldMag (G : ℕ → ℝ) (h : ℝ) : ℝ := bulkMag G (Real.exp (-2*h))

theorem field_fugacity {h : ℝ} (hh : 0 < h) : Real.exp (-2*h) ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩

namespace Stable
open Scale
variable {b : ℕ → Box} {G : ℕ → ℝ} (s : Stable b G)
include s

theorem fieldMag_pos {h : ℝ} (hh : 0 < h) : 0 < fieldMag G h := by
  let t := Real.exp (-2*h)
  have ht : t ∈ Set.Ioo (0:ℝ) 1 := field_fugacity hh
  refine lt_of_lt_of_le (show 0 < (1-t)^2 from sq_pos_of_pos (sub_pos.mpr ht.2)) ?_
  apply ge_of_tendsto (s.magLimit ht)
  filter_upwards with L
  have hd := D_hasSum (b L).w (b L).angle (b L).w_sum ht.1.le ht.2
  have e := hd.summable.le_tsum 0
    (fun j _ => mul_nonneg ((b L).bounds (j+1)).1 (pow_nonneg ht.1.le _))
  rw [hd.tsum_eq] at e
  simp only [zero_add, pow_zero, mul_one, show D (moment (b L).w (b L).angle) 1 = 1 by
    simp [D]] at e
  simpa only [Box.M, one_mul, t] using! (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr ht.2))).mp e

theorem fieldMag_mono : MonotoneOn (fieldMag G) (Set.Ioi (0:ℝ)) := by
  intro h hh k hk he
  exact s.magAntitone (field_fugacity hk) (field_fugacity hh) (Real.exp_le_exp.mpr (by linarith))

private theorem field_log_comp :
    ∀ᶠ k : ℕ in atTop, |Real.log (X G (2^k)) -
      (d k + Real.log (fieldMag G (sample k)))| ≤ Real.log 4 := by
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hn : 2 ≤ (2:ℕ)^k := by simpa using pow_le_pow_right₀ (show (1:ℕ) ≤ 2 by decide) hk
  have hn' : 2 ≤ (2:ℝ)^k := by exact_mod_cast hn
  have hb := s.X_bounds hn
  have he : fieldMag G (sample k) =
      bulkMag G (((2:ℝ)^k-1)/(2^k+1)) := by
    rw [fieldMag, sample, scale_fugacity (by linarith)]
  push_cast at hb
  rw [← he] at hb
  have hm := s.fieldMag_pos (sample_props hk).1
  have hx : 0 < X G (2^k) := lt_of_lt_of_le (by positivity) hb.1
  have hl := Real.log_le_log (by positivity) hb.1
  have hu := Real.log_le_log hx (show X G (2^k) ≤
      4*(2:ℝ)^k * fieldMag G (sample k) by
        linarith [mul_pos (show 0 < (2:ℝ)^k by positivity) hm])
  rw [Real.log_mul (by positivity) hm.ne', Real.log_div (by positivity) (by norm_num),
    Real.log_pow] at hl
  rw [Real.log_mul (by positivity) hm.ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow] at hu
  unfold d
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem field_log_error :
    Tendsto (fun k : ℕ => Real.log (X G (2^k))/d k -
        (1 - time (fieldMag G (sample k))/d k)) atTop (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq, sub_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_
    (d_top.const_div_atTop (Real.log 4))
  filter_upwards [s.field_log_comp, d_top.eventually (eventually_gt_atTop 0)] with k hk hd
  have hd' : 0 < d k := hd
  rw [time, one_sub_div hd'.ne', sub_neg_eq_add, ← sub_div, abs_div, abs_of_pos hd']
  exact div_le_div_of_nonneg_right hk hd'.le

/-- Neither direction requires a scaling ansatz or the existence of a critical exponent. -/
theorem exponent_iff (a : ℝ) :
    Tendsto (fun h => Real.log (fieldMag G h) / Real.log h) (𝓝[>] 0) (𝓝 a) ↔
    Tendsto (fun k : ℕ => Real.log (X G (2^k)) / ((k:ℝ)*Real.log 2)) atTop (𝓝 (1-a)) := by
  have hanti : AntitoneOn (fun h => time (fieldMag G h)) (Set.Ioi (0:ℝ)) := by
    intro x hx y hy hxy
    exact neg_le_neg (Real.log_le_log (s.fieldMag_pos hx) (s.fieldMag_mono hx hy hxy))
  have hi := sampled_iff hanti a
  have he : (fun h => time (fieldMag G h) / time h) =
      (fun h => Real.log (fieldMag G h) / Real.log h) := by funext h; simp [time]
  rw [he] at hi
  rw [hi]
  constructor
  · intro h
    have ht := s.field_log_error.add ((tendsto_const_nhds (x := (1:ℝ))).sub h)
    simpa [d] using ht
  · intro h
    have ht := (tendsto_const_nhds (x := (1:ℝ))).sub (h.sub s.field_log_error)
    simpa [d] using ht

end Stable
end IsingBounds
