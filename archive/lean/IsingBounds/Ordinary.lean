import IsingBounds.Uniform

/-!
# Exact comparison with ordinary fugacity truncation

Here n counts moments, so the order in the paper is n+1. Both pressures
omit the common aligned term. These are identities for every real sequence,
without positivity, convergence, or any hypothesis on a spin system.
-/
noncomputable section
open Finset
namespace IsingBounds

/-- Pressure from the first n terms of the ordinary logarithmic expansion. -/
def ordinary (G : ℕ → ℝ) (n : ℕ) (r : ℝ) :=
  -(∑ j ∈ range n, G (j+1) * r^(j+1) / ((j:ℝ)+1))

/-- The positive upper estimate differs from the ordinary Taylor sum
by precisely two terminal monomials. -/
theorem raw_sub_ordinary (G : ℕ → ℝ) (n : ℕ) (r : ℝ) :
    fillTail G 0 n r - ordinary G n r =
      (2*D G (n+1) - D G n) * r^(n+1) / (2*((n:ℝ)+1))
        - D G (n+1) * r^(n+2) / (2*((n:ℝ)+2)) := by
  induction n with
  | zero =>
    simp [fillTail, seriesPartial, seriesTail_zero_order, ordinary, D]
    ring
  | succ n ih =>
    have step : ordinary G (n+1) r =
        ordinary G n r - G (n+1) * r^(n+1) / ((n:ℝ)+1) := by
      rw [ordinary, sum_range_succ, ordinary]
      ring
    rw [step, show fillTail G 0 (n+1) r =
        fillTail G 0 n r +
          (0 - D G (n+2) / ((n:ℝ)+2)) * (((n:ℝ)+2)*seriesWeight n r)
        by linarith only [fillTail_step G 0 n r]]
    rw [show (n+1)+1 = n+2 by rfl, D_recurrence, seriesWeight]
    push_cast
    rw [show fillTail G 0 n r = _ from sub_eq_iff_eq_add.mp ih]
    field_simp
    ring

/-- Zero-field form, grouped to display the first difference. -/
theorem raw_sub_ordinary_one (G : ℕ → ℝ) (n : ℕ) :
    fillTail G 0 n 1 - ordinary G n 1 =
      (D G (n+1) - D G n) / (2*((n:ℝ)+1))
        + D G (n+1) / (2*((n:ℝ)+1)*((n:ℝ)+2)) := by
  rw [raw_sub_ordinary, one_pow, one_pow]
  field_simp
  ring

/-- The first difference is exactly the formal field derivative at zero,
including the derivative of the aligned term. -/
theorem ordinary_magnetization (G : ℕ → ℝ) (n : ℕ) :
    D G (n+1) - D G n = 1 + 2 * ∑ j ∈ range n, G (j+1) := by
  rw [D_succ]
  ring

end IsingBounds
