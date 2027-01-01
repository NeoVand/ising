import LocalDirectional

/-! Lattice norm laws for the Hamiltonian rate, without assuming curvature
or an analytic dispersion. At h=0 the rate may be degenerate. -/
noncomputable section
namespace FieldParity.Local
open Finset Real Filter Topology IsingWind.Flat
open scoped Classical
variable {κ h : ℝ} (hk : 0 < κ) (hh : 0 ≤ h)

theorem rate_neg (x : Cubic) : lengthRate hk hh (-x) = lengthRate hk hh x := by
  apply tendsto_nhds_unique (inverse_length hk hh (-x))
  simpa only [smul_neg,bulk_neg hk.le hh] using inverse_length hk hh x

theorem rate_triangle (x y : Cubic) :
    lengthRate hk hh (x+y) ≤ lengthRate hk hh x + lengthRate hk hh y := by
  apply le_of_tendsto_of_tendsto (inverse_length hk hh (x+y))
    ((inverse_length hk hh x).add (inverse_length hk hh y))
  filter_upwards with n
  have hp (w : Cubic) : 0 < C h (cubicK κ) w 0 := (physicalCorrelation hk hh).pos w
  have he := log_le_log (mul_pos (hp _) (hp _)) (bulk_product hk.le hh (n • x) (n • y))
  rw [log_mul (hp _).ne' (hp _).ne'] at he
  rw [smul_add,←add_div,← neg_add]
  exact div_le_div_of_nonneg_right (neg_le_neg he) (Nat.cast_nonneg _)

theorem rate_zero : lengthRate hk hh 0 = 0 := by
  apply tendsto_nhds_unique (inverse_length hk hh 0)
  simp only [smul_zero]
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem rate_scale (x : Cubic) (k : ℕ) :
    lengthRate hk hh (k • x) = k * lengthRate hk hh x := by
  by_cases h₀ : k = 0
  · simp [h₀,rate_zero]
  have ht : Tendsto (fun n : ℕ => n*k) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero h₀)) tendsto_id
  apply tendsto_nhds_unique (inverse_length hk hh (k • x))
  apply (((inverse_length hk hh x).comp ht).const_mul (k:ℝ)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Function.comp_apply,Nat.cast_mul,mul_smul]
  field_simp

theorem rate_strict (hp : 0 < h) {x : Cubic} (hx : x ≠ 0) :
    0 < lengthRate hk hh x := by
  have ht : 0 < taxicab x := by
    by_contra! hc
    apply hx
    unfold taxicab at hc
    simp only [abs_eq_max_neg] at hc
    ext j
    fin_cases j <;> simp <;> omega
  exact lt_of_lt_of_le (mul_pos (by exact_mod_cast (show 0 < (taxicab x).toNat by omega))
    (log_pos (one_lt_cosh.mpr (by positivity : 2*h ≠ 0)))) (length_lower hk hh x)

end FieldParity.Local
#print axioms FieldParity.Local.rate_neg
#print axioms FieldParity.Local.rate_triangle
#print axioms FieldParity.Local.rate_zero
#print axioms FieldParity.Local.rate_scale
#print axioms FieldParity.Local.rate_strict
