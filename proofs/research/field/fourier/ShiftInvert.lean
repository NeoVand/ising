import ShiftLoss

/-! From the two shifted deficits to two accurate sector traces. -/
open Finset Spin IsingBand FieldBand
noncomputable section
namespace WindingBand
variable {n : ℕ} [NeZero n] {κ h : ℝ} {e : Grid n} {lam : ℝ}
  {S : Spectrum n} {L : Mom n → ℝ} {r u : ℝ}

/-- Uniform *absolute* error for the physical shifted partition ratio.
The comparison sum is over every grid momentum, including zero. -/
def Matches (κ h : ℝ) (e : Grid n) (t : ℕ) (L : Mom n → ℝ) (r : ℝ) : Prop :=
  ∀ w, ‖(deficit κ h t w : ℂ) - 2 * trig e L w‖ ≤ r

theorem Matches.zero {t : ℕ} (hm : Matches κ h e t L r) :
    |deficit κ h t (0 : Mom n) - 2 * ∑ q, L q| ≤ r := by
  have he := hm 0
  rw [trig_zero,← Complex.ofReal_ofNat 2,← Complex.ofReal_mul,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at he
  exact he

namespace Data
variable (H : Data κ h e lam S)
include H

theorem moment_error {t : ℕ}
    (hu : S.trace t ≤ 1/2) (ht : 20*(S.trace t)^2 ≤ r)
    (hm : Matches κ h e t L r) (q : Mom n) :
    |FieldBand.moment S q t - L q| ≤ r := by
  refine sector_error e (L:=fun q => FieldBand.moment S q t) (M:=L) ?_ q
  intro w
  have hh : |deficit κ h t w - 2*excess κ h lam t w| ≤ r := by
    rw [ratio H.pos]
    exact (linearize (H.excess_bound t w)
      ((H.excess_bound (2*t) (w+w)).trans (trace_square S t)) hu).trans ht
  have hs : ‖(deficit κ h t w : ℂ) - 2 * (excess κ h lam t w : ℂ)‖ ≤ r := by
    rw [← Complex.ofReal_ofNat 2,← Complex.ofReal_mul,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    exact hh
  rw [← H.excess_formula t w]
  have hi := (dist_triangle (2*(excess κ h lam t w : ℂ)) (deficit κ h t w)
    (2*trig e L w))
  simp only [dist_eq_norm] at hi
  rw [norm_sub_rev (2*(excess κ h lam t w : ℂ)) (deficit κ h t w),
    ← mul_sub, norm_mul] at hi
  rw [show ‖(2:ℂ)‖ = 2 by norm_num] at hi
  linarith only [hi,hs,hm w]

theorem two_depths (hu : u ≤ 1/4) (hq : deficit κ h n (0 : Mom n) ≤ u)
    (hr : 80*u^2 ≤ r)
    (h₁ : Matches κ h e n L r) (h₂ : Matches κ h e (2*n) (fun q => L q^2) (r^2)) :
    (∀ q, |FieldBand.moment S q n - L q| ≤ r) ∧
    (∀ q, |FieldBand.moment S q (2*n) - L q^2| ≤ r^2) := by
  have hs := H.small hu hq
  have hsz : S.trace n ≤ 1/2 := by linarith
  have hb : 20*(S.trace n)^2 ≤ r := by
    nlinarith only [hr,pow_le_pow_left₀ (S.trace_nonneg n) hs 2]
  refine ⟨H.moment_error hsz hb h₁, H.moment_error
    ((H.trace_doubling n).trans hsz) ?_ h₂⟩
  have hx := pow_le_pow_left₀ (S.trace_nonneg (2*n)) (trace_square S n) 2
  have hy := pow_le_pow_left₀ (show 0 ≤ 20*(S.trace n)^2 by positivity) hb 2
  nlinarith only [hx,hy,sq_nonneg ((S.trace n)^2)]
end Data
end WindingBand
#print axioms WindingBand.Matches.zero
#print axioms WindingBand.Data.moment_error
#print axioms WindingBand.Data.two_depths
