import ShiftModes

/-!
Finite orthogonality with arbitrary dual labels. No factor of n² is
lost on passing from a uniform shifted trace error to a sector error.
-/
open Finset Spin IsingBand FieldBand
noncomputable section
namespace WindingBand
variable {n : ℕ} [NeZero n] (e : Grid n)

theorem orthogonal (q j : Mom n) :
    (∑ w : Mom n, e q w * e j (-w)) =
      if q = j then (Fintype.card (Mom n) : ℂ) else 0 := by
  classical
  simp only [← AddChar.sub_apply]
  rw [AddChar.sum_eq_ite]
  simp [sub_eq_zero]

theorem invert (L : Mom n → ℝ) (q : Mom n) :
    (∑ w, e q w * trig e L w) =
      (Fintype.card (Mom n) : ℂ) * (L q : ℂ) := by
  classical
  simp only [trig, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, orthogonal]
  simp

theorem sector_error {L M : Mom n → ℝ} {r : ℝ}
    (he : ∀ w, ‖trig e L w - trig e M w‖ ≤ r) (q : Mom n) :
    |L q - M q| ≤ r := by
  have hc : 0 < (Fintype.card (Mom n):ℝ) := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hc).mp
  calc
    _ = ‖(Fintype.card (Mom n):ℂ) * ((L q : ℂ) - M q)‖ := by
      rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs]
      simp
    _ = ‖∑ w, e q w * (trig e L w - trig e M w)‖ := by
      simp only [mul_sub,sum_sub_distrib,invert]
    _ ≤ ∑ _w : Mom n, r := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun w _ => ?_)
      rw [norm_mul, AddChar.norm_apply, one_mul]
      exact he w
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

theorem trig_bound (S : Spectrum n) (t : ℕ) (w : Mom n) :
    ‖trig e (fun q => FieldBand.moment S q t) w‖ ≤ S.trace t := by
  rw [regroup, Spectrum.trace]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_mul, AddChar.norm_apply, one_mul, ← Complex.ofReal_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (S.nonneg i hi) _)]

end WindingBand
#print axioms WindingBand.orthogonal
#print axioms WindingBand.invert
#print axioms WindingBand.sector_error
#print axioms WindingBand.trig_bound
