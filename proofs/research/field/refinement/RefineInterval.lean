import RefineSector

/-! Complete sector and pressure certificates, parameterized by an
arbitrary proven positive lower bound for the Perron power. This permits
both iterates and the stronger closed quadratic expression. -/
noncomputable section
open Real Finset IsingBand FieldBand
namespace MomentInterval
variable {n : ℕ} [NeZero n]
abbrev Traces (n : ℕ) := Mom n → ℕ → ℝ

def ell (z : Traces n) := tight (z 0 (2*n)) (z 0 (4*n))
def ellAt (z : Traces n) (i : ℕ) := iterate (z 0 (2*n)) (z 0 (4*n)) i

def pLow (z : Traces n) (l : ℝ) := (log l - 2 * ∑ q, bHigh z l q)/(n:ℝ)^3
def pHigh (z : Traces n) (l : ℝ) :=
  (log (hi (z 0 (4*n))) - 2 * ∑ q, bLow z l q)/(n:ℝ)^3
def sharpFloor (z : Traces n) := pLow z (ell z)
def sharpCeil (z : Traces n) := pHigh z (ell z)

variable (S : Spectrum n) {lam : ℝ} (hlam : 0 < lam)
    (hv : ∀ i ∈ S.modes, S.val i ≤ 1)
variable {l l' : ℝ}

include hlam hv in
theorem refined_interval (hl : 0 < l) (hlx : l ≤ lam^n) :
    let z := Z S lam
    let p := (log (lam^n) - 2*S.band n)/(n:ℝ)^3
    pLow z l ≤ p ∧ p ≤ pHigh z l := by
  have hh := (tightened S hlam hv).2.2.2.1
  have lb : (∑ q, bLow (Z S lam) l q) ≤ S.band n :=
    sum_le_sum (fun q _ => (refined_sector S hlam hv hl hlx q).1)
  have ub : S.band n ≤ ∑ q, bHigh (Z S lam) l q :=
    sum_le_sum (fun q _ => (refined_sector S hlam hv hl hlx q).2)
  exact ⟨div_le_div_of_nonneg_right (sub_le_sub (log_le_log hl hlx)
    (mul_le_mul_of_nonneg_left ub (by norm_num))) (by positivity),
    div_le_div_of_nonneg_right (sub_le_sub (log_le_log (pow_pos hlam _) hh)
    (mul_le_mul_of_nonneg_left lb (by norm_num))) (by positivity)⟩

include hlam in
theorem raw_nonneg (q : Mom n) (t : ℕ) : 0 ≤ Z S lam q t :=
  mul_nonneg (pow_pos hlam t).le (add_nonneg (mom_nonneg S q t) (delta_nonneg _))

include hlam in
theorem upper_anti (hl : 0 < l) (hl' : l ≤ l') (q : Mom n) :
    bHigh (Z S lam) l' q ≤ bHigh (Z S lam) l q :=
  min_le_min (sub_le_sub (div_le_div_of_nonneg_left (raw_nonneg S hlam _ _) hl hl') le_rfl)
    (sqrt_le_sqrt (sub_le_sub (div_le_div_of_nonneg_left (raw_nonneg S hlam _ _)
      (pow_pos hl 2) (pow_le_pow_left₀ hl.le hl' _)) le_rfl))

include hlam hv in
theorem lower_data (hl : 0 < l) (hl' : l ≤ l') (hm : l' ≤ lam^n) (q : Mom n) :
    let z := Z S lam
    0 ≤ sPlus z l' q ∧ sPlus z l' q ≤ sPlus z l q ∧
    0 ≤ tMinus z q ∧ tMinus z q ≤ (sPlus z l' q)^2 := by
  obtain ⟨hs,ht,_⟩ := raw_bounds S hlam hv (hl.trans_le hl') hm q
  exact ⟨(mom_nonneg S q _).trans hs,
    sub_le_sub (div_le_div_of_nonneg_left (raw_nonneg S hlam _ _) hl hl') le_rfl,
    le_max_left _ _,ht.trans ((moment_square _ _ _).trans
      (pow_le_pow_left₀ (mom_nonneg S q _) hs 2))⟩

include hlam hv in
theorem nested (hl : 0 < l) (hl' : l ≤ l') (hm : l' ≤ lam^n) :
    let z := Z S lam
    pLow z l ≤ pLow z l' ∧ pHigh z l' ≤ pHigh z l := by
  have hn (q) : bLow (Z S lam) l q ≤ bLow (Z S lam) l' q := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := lower_data S hlam hv hl hl' hm q
    exact sharp_anti h₁ h₂ h₃ h₄
  exact ⟨div_le_div_of_nonneg_right (sub_le_sub (log_le_log hl hl')
      (mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => upper_anti S hlam hl hl' q)
        (by norm_num))) (by positivity),
    div_le_div_of_nonneg_right (sub_le_sub le_rfl
      (mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => hn q) (by norm_num))) (by positivity)⟩

include hlam hv in
theorem sharp_inside :
    let z := Z S lam
    floorP z ≤ sharpFloor z ∧ sharpCeil z ≤ ceilingP z := by
  obtain ⟨hh,hl,hm,_,_⟩ := tightened S hlam hv
  have h (q) : lower (Z S lam) q ≤ bLow (Z S lam) (ell (Z S lam)) q := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := lower_data S hlam hv hh hl hm q
    exact sharp_mono h₂ h₁ h₃ h₄
  exact ⟨(nested S hlam hv hh hl hm).1,
    div_le_div_of_nonneg_right (sub_le_sub le_rfl
      (mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => h q) (by norm_num))) (by positivity)⟩

end MomentInterval
#print axioms MomentInterval.refined_interval
#print axioms MomentInterval.raw_nonneg
#print axioms MomentInterval.upper_anti
#print axioms MomentInterval.lower_data
#print axioms MomentInterval.nested
#print axioms MomentInterval.sharp_inside

