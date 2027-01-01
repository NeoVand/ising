import ColorProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
open Real
noncomputable section
namespace FieldColor
def penalty (h : ℝ) (n : ℕ) := 2 / (cosh (2*h)^n + 1)

theorem q_bounds (h : ℝ) : 0 < q h ∧ q h ≤ 1 :=
  ⟨inv_pos.mpr (cosh_pos _),inv_le_one_of_one_le₀ (one_le_cosh _)⟩

theorem penalty_bounds {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n) :
    0 < penalty h n ∧ penalty h n < 1 := by
  have he := one_lt_pow₀ (one_lt_cosh.mpr (by positivity : 2*h ≠ 0)) hn.ne'
  have := cosh_pos (2*h)
  exact ⟨by unfold penalty; positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem penalty_mono (h : ℝ) {k n : ℕ} (hn : n ≤ k) :
    penalty h k ≤ penalty h n := by
  have := cosh_pos (2*h)
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (add_le_add_left (pow_le_pow_right₀ (one_le_cosh _) hn) _)

theorem color_cost (h : ℝ) {k n : ℕ} (hn : n ≤ k) :
    (1-penalty h n) * (1 + q h ^ k) ≤ 1 - q h ^ k := by
  apply le_trans (b := (1-penalty h k)*(1+q h^k))
  · exact mul_le_mul_of_nonneg_right (sub_le_sub_left (penalty_mono h hn) _)
      (by have := (q_bounds h).1; positivity)
  have ha := cosh_pos (2*h)
  simp only [q,penalty,inv_pow]
  field_simp
  linarith

end FieldColor
#print axioms FieldColor.q_bounds
#print axioms FieldColor.penalty_bounds
#print axioms FieldColor.penalty_mono
#print axioms FieldColor.color_cost
