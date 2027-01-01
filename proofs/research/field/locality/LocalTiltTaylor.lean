import PoleLaw

noncomputable section
open Finset Real IsingBand WindingBand
namespace Pole

theorem tilt_taylor (x : ℝ) : exp x ≤ 1+x+x^2*exp |x| := by
  have h : exp x ≤ 1+x*exp x := by
    have ht := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
    rw [← exp_add,neg_add_cancel,exp_zero] at ht
    linarith
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    linarith [mul_le_mul_of_nonneg_left h hx]
  · have he := mul_le_mul_of_nonpos_left (add_one_le_exp x) hx
    have hf := mul_le_mul_of_nonneg_left (one_le_exp_iff.mpr (abs_nonneg x)) (sq_nonneg x)
    linarith

theorem axis_window {d : Offset → ℝ} (hd : Axis d) {u : Offset} {M j : ℕ}
    (hu : u ∈ window M j) : |d u - (j:ℝ)/8| ≤ ((M:ℝ)+1)*j := by
  obtain ⟨ha,hb⟩ := mem_product.mp hu
  have hr : |d u| ≤ (M:ℝ)*j := by
    have hf : |(u.1:ℝ)| ≤ (M:ℝ)*j := by
      rw [abs_le]
      exact_mod_cast mem_Icc.mp ha
    have hg : |(u.2:ℝ)| ≤ (M:ℝ)*j := by
      rw [abs_le]
      exact_mod_cast mem_Icc.mp hb
    rcases hd with rfl|rfl|rfl|rfl
    · exact hf
    · simpa using hf
    · exact hg
    · simpa using hg
  rw [abs_le] at hr ⊢
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j]

def tiltCost (M : ℕ) (a : ℝ) := (4*((M:ℝ)+1)/a)^2

theorem exponential_bound {θ a x : ℝ} {M j : ℕ} (hθ : 0 < θ) (ha : 0 < a)
    (ht : θ * ((M:ℝ)+1) ≤ a/2) (hx : |x| ≤ θ*((M:ℝ)+1)*j) :
    exp x ≤ 1+x+θ^2 * tiltCost M a * exp (a*j) := by
  have hsmall : |x| ≤ a*j/2 := hx.trans (by
    linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) j)])
  have hs : |x| ≤ θ*(4*((M:ℝ)+1)/a) * exp (a*j/4) := by
    apply hx.trans
    have hr : a*j/4 ≤ exp (a*j/4) := by linarith [add_one_le_exp (a*j/4)]
    calc
      _ = θ*(4*((M:ℝ)+1)/a) * (a*j/4) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)
  have hsq := pow_le_pow_left₀ (abs_nonneg x) hs 2
  rw [sq_abs, mul_pow, mul_pow, sq (exp _), ← exp_add] at hsq
  have hE := mul_le_mul hsq (exp_le_exp.mpr hsmall) (exp_pos _).le (by positivity)
  apply (tilt_taylor x).trans
  apply add_le_add le_rfl
  apply hE.trans
  rw [mul_assoc _ (exp _) _, ← exp_add,show (a*j/4 + a*j/4)+(a*j/2)=a*j by ring]
  exact le_rfl

end Pole

#print axioms Pole.exponential_bound
#print axioms Pole.axis_window
