import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Normal convergence on open subsets of a complex normed space.
The derivative bound supplied by Schwarz works in arbitrary dimension. -/
noncomputable section
open Set Metric Filter Topology
namespace SpinOverlap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {V : Set E}
  {ι : Type*} {f : ι → E → ℂ} {u : ι → ℝ}

theorem normal (ho : IsOpen V) (hu : Summable u)
    (hd : ∀ n, DifferentiableOn ℂ (f n) V)
    (h : ∀ n x, x ∈ V → ‖f n x‖ ≤ u n) :
    DifferentiableOn ℂ (fun z => ∑' n, f n z) V := by
  intro z hz
  obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp ho z hz
  have hR' := half_pos hR
  have hsmall : ball z (R/2) ⊆ V :=
    (ball_subset_ball (half_le_self hR.le)).trans hball
  have hd' : ∀ n x, x ∈ ball z (R/2) → HasFDerivAt (f n) (fderiv ℂ (f n) x) x :=
    fun n x hx => ((hd n).differentiableAt (ho.mem_nhds (hsmall hx))).hasFDerivAt
  have he : ∀ n x, x ∈ ball z (R/2) → ‖fderiv ℂ (f n) x‖ ≤ (2*u n)/(R/2) := by
    intro n x hx
    have hsub : ball x (R/2) ⊆ V := by
      intro y hy
      apply hball
      rw [mem_ball] at *
      linarith [dist_triangle y x z]
    apply Complex.norm_fderiv_le_div_of_mapsTo_ball ((hd n).mono hsub) _ hR'
    intro y hy
    rw [mem_closedBall,dist_eq_norm_sub]
    exact (norm_sub_le _ _).trans (by linarith [h n y (hsub hy),h n x (hsmall hx)])
  have hs : Summable fun n => f n z := hu.of_norm_bounded fun n => h n _ hz
  have hh := hasFDerivAt_tsum_of_isPreconnected ((hu.mul_left 2).div_const (R/2))
    isOpen_ball (convex_ball z (R/2)).isPreconnected hd' he
    (mem_ball_self hR') hs (mem_ball_self hR')
  exact hh.differentiableAt.differentiableWithinAt

theorem normal_limit {u : ℕ → ℝ} {B : ℕ → E → ℂ} (ho : IsOpen V) (hu : Summable u)
    (hd : ∀ n, DifferentiableOn ℂ (B n) V)
    (h : ∀ n x, x ∈ V → ‖B (n+1) x - B n x‖ ≤ u n) :
    ∃ A : E → ℂ, DifferentiableOn ℂ A V ∧
      ∀ x ∈ V, Tendsto (fun n => B n x) atTop (𝓝 (A x)) := by
  let f := fun n x => B (n+1) x - B n x
  have hf : ∀ n, DifferentiableOn ℂ (f n) V := fun n => (hd (n+1)).sub (hd n)
  refine ⟨_,(normal ho hu hf h).add (hd 0),?_⟩
  intro x hx
  have hs : Summable fun n => f n x := hu.of_norm_bounded fun n => h n _ hx
  have hl := hs.hasSum.tendsto_sum_nat.add_const (B 0 x)
  have ht (n : ℕ) : ∑ i ∈ Finset.range n, f i x = B n x - B 0 x :=
    Finset.sum_range_sub (fun i => B i x) n
  simpa only [ht,sub_add_cancel,Pi.add_apply] using hl

end SpinOverlap
#print axioms SpinOverlap.normal_limit
