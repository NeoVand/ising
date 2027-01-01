import ColorLocal
import ColorTail
noncomputable section
open IsingCover IsingCover.Periodic IsingWind IsingWind.Flat TilePressure
open Real Finset Filter Topology
open scoped Classical
namespace FieldColor


theorem cost_small {n : ℕ} (hn : 0 < n) {x h : ℝ} (hh : 0 < h)
    (hx : x = exp (-2*h)) (hu : x ≤ 1/8) :
    cost h n ≤ 4 * 2^n * x^n := by
  have hp : 0 < x := hx.symm ▸ exp_pos _
  have hm : penalty h n ≤ 2 * (2*x)^n := by
    have hb := cosh_pos (2*h)
    have hd : (cosh (2*h))⁻¹ ≤ 2*x := by
      rw [hx,neg_mul,exp_neg,cosh_eq,inv_le_iff_one_le_mul₀ (by positivity)]
      field_simp
      linarith [exp_pos (-(2*h))]
    unfold penalty
    calc
      _ ≤ 2 / (cosh (2*h)^n) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by linarith)
      _ ≤ _ := by
        rw [div_eq_mul_inv,← inv_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd _) (by norm_num)
  have hr : penalty h n ≤ 1/2 := by
    have h1 := pow_le_pow_of_le_one (by positivity : 0 ≤ 2*x) (by linarith) hn
    rw [pow_one] at h1
    linarith
  have ha := (penalty_bounds hh hn).1
  have hb : 0 < 1-penalty h n := by linarith
  have ht := log_le_sub_one_of_pos (inv_pos.mpr hb)
  rw [log_inv] at ht
  apply le_trans ht
  apply le_trans (b:=2*penalty h n)
  · rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ hb]
    nlinarith
  · rw [mul_pow] at hm
    linarith

theorem boost {p : ℝ → ℝ} {a : ℕ → ℝ} {n : ℕ} (hn : 0 < n)
    (ha : ∀ j, |a j| ≤ 2)
    (he : ∀ h : ℝ, 0 < h → p h = ∑' j, a j * (exp (-2*h))^j)
    (hd : ∀ h : ℝ, 0 < h → 0 ≤ p h ∧ p h ≤ cost h n / (2*n))
    {h : ℝ} (hh : 0 < h) :
    p h ≤ 2*(exp (-2*h))^n / (1-exp (-2*h)) := by
  have hs : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), |∑' j, a j * x^j| ≤ (4*2^n)*x^n := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with x hx hx'
    change 0 < x at hx
    change x < 1/8 at hx'
    let u := -log x/2
    have hu : 0 < u := by unfold u; linarith [log_neg hx (show x < 1 by linarith)]
    have eq : exp (-2*u) = x := by rw [show -2*u = log x by unfold u;ring,exp_log hx]
    have hd' := hd u hu
    have hi := he u hu
    rw [eq] at hi
    rw [← hi,abs_of_nonneg hd'.1]
    exact hd'.2.trans ((div_le_self (cost_nonneg hn hu)
      (by have : (1:ℝ) ≤ n := by exact_mod_cast hn
          linarith)).trans (cost_small hn hu eq.symm hx'.le))
  rw [he h hh]
  exact (le_abs_self _).trans (ColorTail.bound ha hs (exp_pos _) (exp_lt_one_iff.mpr (by linarith)))
end FieldColor
#print axioms FieldColor.cost_small
#print axioms FieldColor.boost
