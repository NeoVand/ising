import PoleOrigin
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral

/-! A scalar exponential height moment majorizes the vertical power
series and its derivative uniformly over all unitary characters. -/
noncomputable section
open Filter Metric Topology IsingBand WindingBand
namespace Pole
variable {X : Type*} {p : Law} {χ : X → Offset → ℂ} {R : ℝ}

def canonical (p : Law) (χ : X → Offset → ℂ) (y : X) (z : ℂ) :=
  1 - ∑' v : ℕ × Offset, (massAt p v:ℂ) * phase (χ y) z v

def slopeTerm (p : Law) (χ : X → Offset → ℂ) (y : X) (v : ℕ × Offset) (z : ℂ) :=
  (massAt p v:ℂ) * (χ y v.2 * (v.1 * z^(v.1-1)))

theorem canonical_zero (hp : Positive p) (χ : X → Offset → ℂ) (y : X) :
    canonical p χ y 0 = 1 := by
  have hz (v : ℕ × Offset) : (massAt p v:ℂ) * phase (χ y) 0 v = 0 := by
    by_cases he : v.1 = 0
    · simp [massAt,he,hp.no_zero]
    simp [phase,zero_pow he]
  simp [canonical,hz]

theorem series_bound (hp : Positive p) (hu : ∀ y u, ‖χ y u‖ = 1) (_hr : 1 < R)
    (y : X) {z : ℂ} (hz : z ∈ ball (0:ℂ) R) (v : ℕ × Offset) :
    ‖(massAt p v:ℂ) * phase (χ y) z v‖ ≤ massAt p v * ((v.1:ℝ)+1) * R^v.1 := by
  have h₁ : ‖z‖ ≤ R := (show ‖z‖ < R by simpa [mem_ball] using hz).le
  have h₂ : 0 ≤ massAt p v := hp.nonneg _ _
  rw [phase,norm_mul,norm_mul,hu,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg h₂,norm_pow]
  exact mul_le_mul (le_mul_of_one_le_right h₂ (by simp))
    (pow_le_pow_left₀ (norm_nonneg _) h₁ _) (by positivity) (by positivity)

theorem slope_bound (hp : Positive p) (hu : ∀ y u, ‖χ y u‖ = 1) (hr : 1 < R)
    (y : X) {z : ℂ} (hz : z ∈ ball (0:ℂ) R) (v : ℕ × Offset) :
    ‖slopeTerm p χ y v z‖ ≤ massAt p v * ((v.1:ℝ)+1) * R^v.1 := by
  have h₁ : ‖z‖ ≤ R := (show ‖z‖ < R by simpa [mem_ball] using hz).le
  have h₂ : 0 ≤ massAt p v := hp.nonneg _ _
  have h₃ : ‖z‖^(v.1-1) ≤ R^v.1 := (pow_le_pow_left₀ (norm_nonneg _) h₁ _).trans
    (pow_le_pow_right₀ hr.le (Nat.sub_le _ _))
  rw [slopeTerm,norm_mul,norm_mul,hu,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg h₂,norm_mul,Complex.norm_natCast,norm_pow,←mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) h₂) h₃
    (by positivity) (by positivity)

theorem canonical_series (hp : Positive p) (hu : ∀ y u, ‖χ y u‖ = 1) (hr : 1 < R)
    (hs : Summable (fun v : ℕ × Offset => massAt p v * ((v.1:ℝ)+1) * R^v.1))
    (y : X) (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 1) :
    HasSum (fun v => (massAt p v:ℂ) * phase (χ y) z v) (1 - canonical p χ y z) := by
  rw [canonical,sub_sub_cancel]
  exact (Summable.of_norm_bounded hs
    (series_bound hp hu hr y (closedBall_subset_ball hr hz))).hasSum

theorem canonical_deriv (hp : Positive p) (hu : ∀ y u, ‖χ y u‖ = 1) (hr : 1 < R)
    (hs : Summable (fun v : ℕ × Offset => massAt p v * ((v.1:ℝ)+1) * R^v.1))
    (y : X) {z : ℂ} (hz : z ∈ ball (0:ℂ) R) :
    HasDerivAt (canonical p χ y) (-(∑' v, slopeTerm p χ y v z)) z := by
  let g := fun (v : ℕ × Offset) (w : ℂ) => (massAt p v:ℂ) * phase (χ y) w v
  have h (v : ℕ × Offset) (w : ℂ) (_ : w ∈ ball (0:ℂ) R) :
      HasDerivAt (g v) (slopeTerm p χ y v w) w :=
    ((hasDerivAt_pow v.1 w).const_mul (χ y v.2)).const_mul (massAt p v:ℂ)
  have ht : Summable (fun v => g v z) :=
    Summable.of_norm_bounded hs (series_bound hp hu hr y hz)
  have hd := hasDerivAt_tsum_of_isPreconnected hs isOpen_ball (convex_ball _ _).isPreconnected
    h (fun v _ hw => slope_bound hp hu hr y hw v) hz ht hz
  exact hd.const_sub 1

end Pole
#print axioms Pole.canonical_zero
#print axioms Pole.canonical_series
#print axioms Pole.canonical_deriv
