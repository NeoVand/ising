import IsingBounds.KaramataPower
import IsingBounds.HighTempMean
import IsingBounds.PressureLaw

/-!
# From the magnetization power law to the cumulative Fejér squares

The factor 2 in the exponential fugacity gives 2^(-a) in the leading
coefficient. All asymptotics are conditional only on the indicated
positive-field power law, including both endpoints a=0 and a=1.
-/
noncomputable section
open Filter Topology Real Finset
namespace IsingBounds
namespace Karamata

private theorem half_tendsto :
    Tendsto (fun x : ℝ => x/2) (𝓝[>] 0) (𝓝[>] 0) := by
  have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using h.div_const 2,?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact div_pos (show 0 < x from hx) (by norm_num : (0:ℝ) < 2)

private theorem ratio_tendsto :
    Tendsto (fun x : ℝ => x / (1 - exp (-x))) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => -x) (𝓝[>] 0) (𝓝[≠] 0) := by
    have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hi.neg,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (neg_lt_zero.mpr (show 0 < x from hx)).ne
  have hs := (Real.hasDerivAt_exp 0).tendsto_slope.comp h
  rw [Real.exp_zero] at hs
  have hh := hs.inv₀ one_ne_zero
  rw [inv_one] at hh
  apply hh.congr'
  filter_upwards with x
  simp only [Function.comp_apply, slope_def_field, sub_zero, Real.exp_zero, inv_div]
  rw [← neg_sub 1 (exp (-x)),neg_div_neg_eq]

private theorem laplace_eq (G : ℕ → ℝ) (a : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ ((2:ℝ)-a) * laplace (fun j => D G (j+1)) x =
    fieldMag G (x/2) / (x/2)^a * (x / (1-exp (-x)))^2 / (2:ℝ)^a := by
  have he : 0 < 1-exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  rw [fieldMag, show -2*(x/2) = -x by ring, bulkMag, laplace,
    rpow_sub hx, Real.rpow_two, Real.div_rpow hx.le (by norm_num : (0:ℝ) ≤ 2)]
  have hp := Real.rpow_pos_of_pos hx a
  have hp' := Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) a
  field_simp

theorem laplace_limit {G : ℕ → ℝ} {a A : ℝ}
    (hm : Tendsto (fun h : ℝ => fieldMag G h / h^a) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun x : ℝ => x ^ ((2:ℝ)-a) * laplace (fun j => D G (j+1)) x)
      (𝓝[>] 0) (𝓝 (A / (2:ℝ)^a)) := by
  have hh := ((hm.comp half_tendsto).mul (ratio_tendsto.pow 2)).div_const ((2:ℝ)^a)
  rw [one_pow, mul_one] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (laplace_eq G a hx).symm

end Karamata

namespace Stable
variable {b : ℕ → Box} {G : ℕ → ℝ} (s : Stable b G)
include s

private theorem D_exp_summable (x : ℝ) (hx : 0 < x) :
    Summable (fun j : ℕ => D G (j+1) * exp (-x)^j) := by
  have ht := (exp_pos (-x)).le
  have ht' := exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have hs := ((Taub.first_moment ht ht').summable.add
    (summable_geometric_of_lt_one ht ht')).mul_left 2
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (s.bounds _).1 (pow_nonneg ht j)) _ hs
  intro j
  calc
    _ ≤ 2*((j+1:ℕ):ℝ) * exp (-x)^j :=
      mul_le_mul_of_nonneg_right (s.bounds _).2 (pow_nonneg ht j)
    _ = _ := by push_cast; ring

theorem karamata {a A : ℝ} (ha : a < 2) (hA : 0 < A)
    (hm : Tendsto (fun h : ℝ => fieldMag G h / h^a) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun n => HighTemp.S G n / (n:ℝ)^((2:ℝ)-a)) atTop
      (𝓝 (A / (2:ℝ)^a / Gamma (3-a))) := by
  rw [show 3-a = 2-a+1 by ring]
  exact Karamata.power_series (sub_pos.mpr ha) (by positivity)
    (fun j => (s.bounds (j+1)).1) s.D_exp_summable (Karamata.laplace_limit hm)

theorem karamata_exists {a A : ℝ} (ha : a ≤ 1) (hA : 0 < A)
    (hm : Tendsto (fun h : ℝ => fieldMag G h / h^a) (𝓝[>] 0) (𝓝 A)) :
    ∃ B : ℝ, 0 < B ∧
      Tendsto (fun n => HighTemp.S G n / (n:ℝ)^((2:ℝ)-a)) atTop (𝓝 B) := by
  refine ⟨_,?_,s.karamata (by linarith) hA hm⟩
  exact div_pos (by positivity) (Gamma_pos_of_pos (by linarith))

end Stable

theorem Torus.karamata (K : ℝ) (hK : 0 ≤ K) {a A : ℝ} (ha : a < 2) (hA : 0 < A)
    (hm : Tendsto (fun h : ℝ => deriv (Torus.bulk K) h / h^a) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun n => HighTemp.S (Torus.moments K) n / (n:ℝ)^((2:ℝ)-a)) atTop
      (𝓝 (A / (2:ℝ)^a / Gamma (3-a))) := by
  apply (Torus.cubes_cubicFamily K hK).stable.karamata ha hA
  apply hm.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [Torus.mag_eq K hK hh]
  rfl

end IsingBounds
