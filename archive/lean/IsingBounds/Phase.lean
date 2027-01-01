import IsingBounds.PhaseField
import IsingBounds.PhaseGrowth
import IsingBounds.ResponseChi

/-!
# Consequences of the response bounds

The finite and infinite limits refer to the **unsubtracted** quantity
M(h)/h as h tends to zero from the right. The critical and subcritical
statements take the corresponding external Ising estimates as hypotheses.
-/
noncomputable section
open Filter Topology Finset
namespace IsingBounds

theorem Scale.scale_limit : Tendsto (fun n : ℕ => scale n) atTop (𝓝[>] 0) := by
  have hb : ∀ᶠ n : ℕ in atTop, 0 < scale n ∧ scale n ≤ 2/n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hp : (0:ℝ) < n := by linarith
    exact ⟨lt_of_lt_of_le (by positivity) (scale_bounds hn').1, (scale_bounds hn').2⟩
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, hb.mono (fun _ h => h.1)⟩
  exact squeeze_zero' (hb.mono (fun _ h => h.1.le)) (hb.mono (fun _ h => h.2))
    (tendsto_natCast_atTop_atTop.const_div_atTop 2)

namespace Stable
open Scale
variable {b : ℕ → Box} {G : ℕ → ℝ} (s : Stable b G)
include s

/-- Both limits exist in the extended sense and coincide. -/
theorem field_response_limit :
    (Tendsto (fun h => fieldMag G h / h) (𝓝[>] 0) atTop ∧
      Tendsto (X G) atTop atTop) ∨
    ∃ χ : ℝ, Tendsto (fun h => fieldMag G h / h) (𝓝[>] 0) (𝓝 χ) ∧
      Tendsto (X G) atTop (𝓝 χ) := by
  rcases s.response_limit with ⟨hc,hx⟩ | ⟨χ,hc,hx⟩
  · exact Or.inl ⟨susceptibility_infinite_iff.mpr hc,hx⟩
  · exact Or.inr ⟨χ,susceptibility_iff.mpr hc,hx⟩

/-- In the finite case the response is a sum of nonnegative dyadic increments. -/
theorem dyadic_susceptibility {χ : ℝ}
    (hc : Tendsto (fun h => fieldMag G h / h) (𝓝[>] 0) (𝓝 χ)) :
    (∀ n : ℕ, 0 < n → X G n ≤ χ) ∧
    HasSum (fun k : ℕ => X G (2^(k+1)) - X G (2^k)) χ := by
  have ht := susceptibility_iff.mp hc
  refine ⟨fun n hn => s.X_le_chi_limit ht hn, ?_⟩
  have hd (k : ℕ) : 0 ≤ X G (2^(k+1)) - X G (2^k) :=
    sub_nonneg.mpr (s.X_dyadic_mono (Nat.le_succ k))
  rw [hasSum_iff_tendsto_nat_of_nonneg hd]
  apply ((s.X_tendsto_chi ht).comp
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ)<2 by decide))).congr'
  filter_upwards with n
  rw [sum_range_sub (fun k => X G (2^k)), pow_zero, show X G 1 = 0 by simp [X], sub_zero]
  rfl

theorem ordered_response (hm : 0 < spontaneous G) :
    Tendsto (X G) atTop atTop := by
  have hp : 0 < 2*spontaneous G / 3 := by positivity
  apply (s.X_growth.pos_mul_atTop hp tendsto_natCast_atTop_atTop).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ _ (by positivity)

theorem sublinear_response (hm : spontaneous G = 0) :
    Tendsto (fun n : ℕ => X G n / n) atTop (𝓝 0) := by
  simpa [hm] using s.X_growth

/-- Consequence of the small-field critical magnetization lower bound.
The numerical constant is deliberately rounded down. -/
theorem critical_response {c : ℝ} (hc : 0 < c)
    (hm : ∀ᶠ h in 𝓝[>] (0:ℝ), c * h^((1:ℝ)/3) ≤ fieldMag G h) :
    ∀ᶠ n : ℕ in atTop, c/8 * (n:ℝ)^((2:ℝ)/3) ≤ X G n := by
  filter_upwards [eventually_ge_atTop 2, scale_limit.eventually hm] with n hn he
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hl := (scale_bounds hn').1
  have hs : 0 < scale n := lt_of_lt_of_le (by positivity) hl
  have hx := (s.X_bounds hn).1
  rw [← scale_fugacity (show (1:ℝ)<n by linarith)] at hx
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left he (by positivity)) hx)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (3:ℕ) ≠ 0 by decide)).mp
  rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_mul_natCast hs.le, show (2:ℝ)/3 * ((3:ℕ):ℝ) = ((2:ℕ):ℝ) by norm_num,
    show (1:ℝ)/3 * ((3:ℕ):ℝ) = 1 by norm_num, Real.rpow_natCast, Real.rpow_one]
  calc
    _ ≤ ((n:ℝ)/4)^3 * (c^3 * (1/(2*n))) := by
      field_simp
      norm_num
    _ ≤ _ := by gcongr

end Stable
end IsingBounds
