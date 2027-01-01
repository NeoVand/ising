import PoleTilt

/-! A tilted one-block estimate gives the angular estimate up to double height. -/
noncomputable section
open Finset Real IsingBand WindingBand
namespace Pole
variable {p : Law} {δ θ : ℝ} {t n : ℕ} {x : Offset}

theorem axis_far (ht : t ≤ 2*n) (hf : Far n x) :
    ∃ d, Axis d ∧ (t:ℝ) ≤ 4*d x := by
  rcases hf with h|h
  · by_cases hx : 0 ≤ x.1
    · rw [abs_of_nonneg hx] at h
      exact ⟨_,Or.inl rfl,by exact_mod_cast (show (t:ℤ) ≤ 4*x.1 by omega)⟩
    · rw [abs_of_neg (lt_of_not_ge hx)] at h
      exact ⟨_,Or.inr (Or.inl rfl),by exact_mod_cast (show (t:ℤ) ≤ 4*(-x.1) by omega)⟩
  · by_cases hx : 0 ≤ x.2
    · rw [abs_of_nonneg hx] at h
      exact ⟨_,Or.inr (Or.inr (Or.inl rfl)),by exact_mod_cast (show (t:ℤ) ≤ 4*x.2 by omega)⟩
    · rw [abs_of_neg (lt_of_not_ge hx)] at h
      exact ⟨_,Or.inr (Or.inr (Or.inr rfl)),by exact_mod_cast (show (t:ℤ) ≤ 4*(-x.2) by omega)⟩

theorem combine_rate (m δ : ℝ) (t : ℕ) :
    rate (m+δ) t = rate m t * rate δ t := by
  unfold rate
  rw [← exp_add]
  congr 1
  ring

theorem Tilt.angular (h : Tilt p θ) (hp : Positive p) (hθ : 0 ≤ θ) (hδ : δ ≤ θ/8)
    (m : ℝ) (ht : t ≤ 2*n) (hf : Far n x) :
    |amplitude p m t x| ≤ (t:ℝ)*rate (m+δ) t := by
  obtain ⟨d,hd,hx⟩ := axis_far ht hf
  have hw : 0 < weight θ d t x := exp_pos _
  have hu := hp.unrooted_bound t x
  have hl : (unrooted p t).coeff x ≤ rate δ t := by
    apply hu.2.trans
    apply ((le_div_iff₀ hw).mpr (h.reach_bound hp t t hd x)).trans
    rw [weight,one_div,← exp_neg,rate]
    apply exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hx hθ, mul_le_mul_of_nonneg_right hδ
      (Nat.cast_nonneg (α := ℝ) t)]
  rw [amplitude,abs_of_nonneg (mul_nonneg (rate_pos _ _).le
    (mul_nonneg (Nat.cast_nonneg _) hu.1)),combine_rate,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl
    (rate_pos _ _).le) (Nat.cast_nonneg _)

end Pole
#print axioms Pole.axis_far
#print axioms Pole.combine_rate
#print axioms Pole.Tilt.angular
