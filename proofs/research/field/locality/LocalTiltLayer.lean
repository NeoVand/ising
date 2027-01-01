import LocalTiltTaylor

noncomputable section
open Finset Real IsingBand WindingBand
namespace Pole
variable {p : Law}

def layer (p : Law) (j : ℕ) := ∑ u ∈ (p j).coeff.support, (p j).coeff u
def Centered (p : Law) := ∀ d, Axis d → ∀ j,
  (∑ u ∈ (p j).coeff.support, (p j).coeff u * d u) = 0
def Moment (p : Law) (a : ℝ) := Summable (fun j : ℕ => layer p j * Real.exp (a*j))

theorem layer_hasSum (H : HasSum (massAt p) 1) : HasSum (layer p) 1 := by
  have hs := H.summable
  have he : layer p = fun t => ∑' u, massAt p (t,u) := by
    funext t
    rw [tsum_eq_sum (s:=(p t).coeff.support)]
    · rfl
    · exact fun u hu => Finsupp.notMem_support_iff.mp hu
  rw [he]
  exact hs.prod.hasSum_iff.mpr (hs.tsum_prod.symm.trans H.tsum_eq)

theorem layer_nonneg (hp : Positive p) (j : ℕ) : 0 ≤ layer p j :=
  sum_nonneg fun u _ => hp.nonneg j u

theorem weighted_layer {M : ℕ} {a θ : ℝ} (hp : Positive p)
    (hc : Cone p M) (hz : Centered p) (ha : 0 < a)
    (hθ : 0 < θ) (ht : θ * ((M:ℝ)+1) ≤ a/2) {d : Offset → ℝ} (hd : Axis d) (j : ℕ) :
    (∑ u ∈ (p j).coeff.support, (p j).coeff u * weight θ d j u) ≤
    (1-θ/8)*layer p j + θ^2*tiltCost M a*(layer p j*exp (a*j)) := by
  by_cases hj : j = 0
  · subst j
    simp [layer,hp.no_zero]
  let B := (1-θ/8)+θ^2*tiltCost M a*exp (a*j)
  calc
    _ ≤ ∑ u ∈ (p j).coeff.support, (B*(p j).coeff u + θ*((p j).coeff u*d u)) := by
      apply sum_le_sum
      intro u hu
      have hd' := axis_window hd (hc _ _ (Finsupp.mem_support_iff.mp hu))
      have hx : |θ*(d u-j/8)| ≤ θ*((M:ℝ)+1)*j := by
        rw [abs_mul,abs_of_pos hθ,mul_assoc]
        exact mul_le_mul_of_nonneg_left hd' hθ.le
      have hp' := hp.nonneg j u
      apply (mul_le_mul_of_nonneg_left (exponential_bound hθ ha ht hx) hp').trans
      have h1 : (1:ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
      dsimp only [B]
      linarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg hθ.le hp')]
    _ = _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,hz d hd j]
      unfold B layer
      ring

end Pole

#print axioms Pole.weighted_layer
