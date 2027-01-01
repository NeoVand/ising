import LocalTiltLayer

/-! A single positive parameter works for every finite height cutoff
and every signed direction. The first-order saving is proportional
to the truncated mass, so no lower bound on an individual atom is needed. -/
noncomputable section
open Finset Real IsingBand WindingBand
namespace Pole

theorem tilt_exists {p : Law} {M : ℕ} {a : ℝ} (hp : Positive p)
    (hs : HasSum (massAt p) 1) (hc : Cone p M) (hz : Centered p)
    (ha : 0 < a) (hm : Moment p a) : ∃ θ : ℝ, 0 < θ ∧ Tilt p θ := by
  let C := ∑' j : ℕ, layer p j * exp (a*j)
  have hC : 0 ≤ C := tsum_nonneg fun j => mul_nonneg (layer_nonneg hp j) (exp_pos _).le
  have hK : 0 ≤ tiltCost M a := sq_nonneg _
  let θ := min 1 (min ((a/2)/((M:ℝ)+1)) ((1/8)/(1+tiltCost M a*C)))
  have hθ : 0 < θ := by unfold θ; positivity
  have ht : θ * ((M:ℝ)+1) ≤ a/2 :=
    (le_div_iff₀ (by positivity : 0 < (M:ℝ)+1)).mp
      ((min_le_right _ _).trans (min_le_left _ _))
  have hm1 : θ ≤ 1 := min_le_left _ _
  have hgain : θ*(tiltCost M a*C) ≤ 1/8 := by
    have ht' : θ*(1+tiltCost M a*C) ≤ 1/8 :=
      (le_div_iff₀ (by positivity : 0 < 1+tiltCost M a*C)).mp
        ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  refine ⟨θ,hθ,?_⟩
  intro d hd t
  have hl := (layer_hasSum hs).summable.sum_le_tsum (range (t+1))
    (fun i _ => layer_nonneg hp i)
  rw [(layer_hasSum hs).tsum_eq] at hl
  unfold Moment at hm
  have hM := hm.sum_le_tsum (range (t+1))
    (fun i _ => mul_nonneg (layer_nonneg hp i) (exp_pos _).le)
  apply le_trans (sum_le_sum (fun j _ => weighted_layer hp hc hz ha hθ ht hd j))
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  apply (add_le_add (mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 1-θ/8))
    (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ θ^2*tiltCost M a))).trans
  change (1-θ/8)*1+θ^2*tiltCost M a*C ≤ 1
  linarith only [mul_le_mul_of_nonneg_left hgain hθ.le]

end Pole

#print axioms Pole.tilt_exists
