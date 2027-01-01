import ShiftFourier
import ShiftPerron

/-!
Recover the translated trace from a doubled transfer ratio without a
spectral gap input. Control the nonlinear error at both depths by the
single unshifted value at depth n.
-/
open Finset Spin IsingBand FieldBand
noncomputable section
namespace WindingBand

def drop (x y : ℝ) := 1 - (1+y)/(1+x)^2

theorem small_trace {x y u : ℝ} (hx : 0 ≤ x) (hy : y ≤ x)
    (hu : u ≤ 1/4) (hq : drop x y ≤ u) : x ≤ 2*u := by
  have hp : 0 < 1+x := by linarith
  have hh : (1-u)*(1+x) ≤ 1 := by
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [one_mul,mul_assoc,← sq]
    apply le_trans _ (add_le_add_right hy 1)
    apply (le_div_iff₀ (pow_pos hp 2)).mp
    unfold drop at hq
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hu hx]

theorem linearize {x y U : ℝ}
    (hx : |x| ≤ U) (hy : |y| ≤ U^2) (hu : U ≤ 1/2) :
    |drop x y - 2*x| ≤ 20*U^2 := by
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
  have hp : 0 < 1+x := by linarith
  have ht : 1/4 ≤ (1+x)^2 := by nlinarith [sq_nonneg (x+1/2)]
  have hs : x^2 ≤ U^2 := by
    simpa using (pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have hhi : (3+2*x)*x^2 ≤ 4*U^2 := by
    nlinarith only [hs,mul_le_mul_of_nonneg_right (show 3+2*x ≤ 4 by linarith) (sq_nonneg x)]
  have hlo : 0 ≤ (3+2*x)*x^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  rw [show drop x y - 2*x = (-((3+2*x)*x^2)-y)/(1+x)^2 by
    unfold drop
    field_simp
    ring]
  rw [abs_div,abs_of_pos (pow_pos hp 2),div_le_iff₀ (pow_pos hp 2)]
  have hb := mul_le_mul_of_nonneg_left ht (sq_nonneg U)
  rw [abs_le]
  constructor <;> linarith only [hhi,hlo,hy₁,hy₂,hb,sq_nonneg U]

variable {n : ℕ} [NeZero n] {κ h : ℝ}

def deficit (κ h : ℝ) (t : ℕ) (w : Mom n) : ℝ :=
  1 - shiftedZ κ h (2*t) (w+w) / (shiftedZ κ h t w)^2

def excess (κ h lam : ℝ) (t : ℕ) (w : Mom n) : ℝ :=
  shiftedZ κ h t w / lam^t - 1

theorem ratio (hl : 0 < lam) (κ h : ℝ) (t : ℕ) (w : Mom n) :
    deficit κ h t w =
      drop (excess κ h lam t w) (excess κ h lam (2*t) (w+w)) := by
  unfold deficit drop excess
  rw [add_sub_cancel,add_sub_cancel, Nat.mul_comm 2 t,pow_mul,div_pow]
  rw [div_div_div_cancel_right₀ (pow_pos (pow_pos hl t) 2).ne']

namespace Data
variable {e : Grid n} {lam : ℝ} {S : Spectrum n} (H : Data κ h e lam S)
include H

theorem excess_formula (t : ℕ) (w : Mom n) :
    (excess κ h lam t w : ℂ) = trig e (fun q => FieldBand.moment S q t) w := by
  obtain ⟨_,_,_,hv,hl,he,hc,hd,hχ⟩ := H
  have hh : (lam:ℂ)^t ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hl.ne')
  unfold excess
  rw [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_pow,
    twisted_partition hc hv he hl hd e hχ, mul_div_cancel_left₀ _ hh, add_sub_cancel_left]

theorem excess_bound (t : ℕ) (w : Mom n) :
    |excess κ h lam t w| ≤ S.trace t := by
  simpa only [← H.excess_formula t w, Complex.norm_real,Real.norm_eq_abs] using
    trig_bound e S t w

theorem excess_zero (t : ℕ) : excess κ h lam t (0 : Mom n) = S.trace t := by
  rw [excess,unshifted,H.Z,mul_div_cancel_left₀ _ (pow_pos H.pos t).ne', add_sub_cancel_left]

theorem at_zero (t : ℕ) :
    deficit κ h t (0 : Mom n) = drop (S.trace t) (S.trace (2*t)) := by
  rw [ratio H.pos,zero_add,H.excess_zero,H.excess_zero]

theorem small {u : ℝ} (hu : u ≤ 1/4)
    (hq : deficit κ h n (0 : Mom n) ≤ u) : S.trace n ≤ 2*u := by
  rw [H.at_zero] at hq
  exact small_trace (S.trace_nonneg n) (H.trace_doubling n) hu hq

end Data
end WindingBand
#print axioms WindingBand.small_trace
#print axioms WindingBand.linearize
#print axioms WindingBand.ratio
#print axioms WindingBand.Data.excess_formula
#print axioms WindingBand.Data.excess_bound
#print axioms WindingBand.Data.at_zero
#print axioms WindingBand.Data.small
