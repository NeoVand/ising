import IsingBounds.Fejer
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Real.Sqrt

/-!
# The modulus of continuity of the Fejér squares

For each angle the sum of the first m+n exponentials splits into two
vectors of lengths √Dₘ and √Dₙ. The quadratic form in the two vectors
remains nonnegative after averaging, even at a zero angle.
-/

noncomputable section
open Finset
namespace IsingBounds

private theorem fejerD_max (θ : ℝ) (h : Real.cos θ = 1) (n : ℕ) :
    fejerD θ n = (n:ℝ)^2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [fejerD, D]
  | one => simp [fejerD, D]
  | more n ih ih' =>
    rw [fejerD_rec, h, ih, ih']
    push_cast
    ring

private theorem fejerD_quad (θ : ℝ) (m n : ℕ) (x : ℝ) :
    0 ≤ fejerD θ m * (x*x) +
      (fejerD θ (m+n) - fejerD θ m - fejerD θ n) * x + fejerD θ n := by
  rcases (Real.cos_le_one θ).lt_or_eq with lt|eq
  · apply nonneg_of_mul_nonneg_right _ (show 0 < 1 - Real.cos θ by linarith)
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc (1 - Real.cos θ)
      (fejerD θ (m+n) - fejerD θ m - fejerD θ n) x, mul_sub, mul_sub,
      fejerD_identity, fejerD_identity, fejerD_identity, Nat.cast_add, add_mul, Real.cos_add]
    have ha := Real.cos_sq_add_sin_sq ((m:ℝ)*θ)
    have hb := Real.cos_sq_add_sin_sq ((n:ℝ)*θ)
    let a := (1 - Real.cos ((m:ℝ)*θ))*x - (1 - Real.cos ((n:ℝ)*θ))
    let b := Real.sin ((m:ℝ)*θ)*x + Real.sin ((n:ℝ)*θ)
    apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 2 by norm_num)
    calc
      0 ≤ a^2 + b^2 := by positivity
      _ = _ := by
        dsimp [a,b]
        linear_combination x^2 * ha + hb
  · rw [fejerD_max θ eq, fejerD_max θ eq, fejerD_max θ eq, Nat.cast_add]
    convert sq_nonneg ((m:ℝ)*x+n) using 1
    ring

variable {ι : Type} [Fintype ι]

/-- A Cauchy–Schwarz inequality after averaging the split squares. -/
theorem D_cross_le (w θ : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (m n : ℕ) :
    (D (moment w θ) (m+n) - D (moment w θ) m - D (moment w θ) n)^2 ≤
      4 * D (moment w θ) m * D (moment w θ) n := by
  apply sub_nonpos.mp
  apply discrim_le_zero
  intro x
  simp_rw [D_moment w θ hs, ← sum_sub_distrib, sum_mul, ← sum_add_distrib]
  apply sum_nonneg
  intro i _
  convert mul_nonneg (hw i) (fejerD_quad (θ i) m n x) using 1
  ring

private theorem sqrt_triangle_abs {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : (c - a - b)^2 ≤ 4*a*b) :
    |Real.sqrt c - Real.sqrt a| ≤ Real.sqrt b := by
  have h' : (c + a - b)^2 ≤ (2*Real.sqrt a*Real.sqrt c)^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hc]
    nlinarith only [h]
  have h'' : c + a - b ≤ 2*Real.sqrt a*Real.sqrt c :=
    le_of_sq_le_sq h' (by positivity)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [sq_abs, sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc]
  linarith

theorem D_sqrt_continuity (w θ : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hm : ∀ t : ℝ, 0 ≤ t → t < 1 → mag w θ t ≤ 1) (m n : ℕ) :
    |Real.sqrt (D (moment w θ) (m+n)) - Real.sqrt (D (moment w θ) m)| ≤
      Real.sqrt (2*(n:ℝ)) := by
  have bd := D_bound w θ hw hs hm
  exact (sqrt_triangle_abs (bd m).1 (bd n).1 (bd (m+n)).1 (D_cross_le w θ hw hs m n)).trans
    (Real.sqrt_le_sqrt (bd n).2)

end IsingBounds
