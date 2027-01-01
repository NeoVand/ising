import ChainConcrete
import TransferLimit

/-! Sharpened local jump bounds. In this scalar regime the perturbation
inequality itself implies a much smaller activity budget than 1/5. -/
open Finset Spin IsingBand
noncomputable section
namespace DiagonalStrict
variable {p u z : ℝ} {T : Type} [DecidableEq T]

def δ (p u z : ℝ) := small ((1-p)*z-p) ((1-p)*z) u

theorem budget (hr : Regime p u z) :
    0 < δ p u z ∧ 144*(δ p u z)^2 < lead p u z ∧
    lead p u z ≤ δ p u z ∧ δ p u z ≤ 1/100 ∧
    (1-p)*z*u*(1+4*u)^6 ≤ δ p u z := by
  let B := (1-p)*z
  have hB : p ≤ B := hr.lower
  have hB' : 0 ≤ B := hr.nonneg.trans hB
  have hu := hr.interaction
  have h1 : 0 < 1-p := by
    have hp := hr.prob
    by_contra! hn
    have h : 1-p = 0 := by linarith
    unfold B at hB
    rw [h,zero_mul] at hB
    linarith
  have hz := hr.occupied
  have hl : 0 < lead p u z := by unfold lead; positivity
  have hh : 144*(δ p u z)^2 < lead p u z := by
    have hs := hr.strict
    unfold err at hs
    unfold δ
    linarith
  have hg : B*u*(1+4*u)^6 ≤ δ p u z := by
    change B*u*(1+4*u)^6 ≤ B-p+B*bump u+4*(B*u)*(1+bump u)
    have hb := bump_pos hu.le
    have he : (1+4*u)^6 = 1+bump u := by unfold bump; ring
    rw [he]
    linarith only [hB,mul_nonneg hB' hb,
      mul_nonneg (mul_nonneg hB' hu.le) (show 0 ≤ 1+bump u by linarith)]
  have hll : lead p u z ≤ δ p u z :=
    le_trans (mul_le_mul_of_nonneg_left
      (show 1-p ≤ (1+4*u)^6 by
        exact (sub_le_self _ hr.nonneg).trans (one_le_pow₀ (by linarith)))
        (show 0 ≤ B*u by positivity)) hg
  have hd := hl.trans_le hll
  refine ⟨hd,hh,hll,?_,hg⟩
  apply le_of_mul_le_mul_left _ hd
  linarith

theorem lower_heat (hr : Regime p u z) (k : ℕ) (hk : k ≤ 6) :
    let a := z*(1+u)^k
    let b := z*(1+u)^(k+1)
    9/10 * lead p u z ≤ b/(1+b) - a/(1+a) := by
  let a := z*(1+u)^k
  let b := z*(1+u)^(k+1)
  have hu := hr.interaction
  have hz := hr.occupied
  have hp := sub_nonneg.mpr hr.prob
  have cap (j : ℕ) (hj : j ≤ 7) : (1-p)*(1+z*(1+u)^j) ≤ 101/100 := by
    have hs := (budget hr).2.2.2.1
    unfold δ at hs
    rw [small_formula] at hs
    have hv : (1+u)^j ≤ radius u :=
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1+u) hj).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) _)
    linarith only [hs,mul_le_mul_of_nonneg_left hv (mul_nonneg hp hz.le)]
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have he : b = a*(1+u) := by unfold a b;rw [pow_succ,mul_assoc]
  have hc : (1-p)*(1+a)*((1-p)*(1+b)) ≤ 10/9 := by
    apply le_trans (mul_le_mul (cap k (by omega)) (cap _ (by omega))
      (show 0 ≤ (1-p)*(1+b) by positivity) (by norm_num))
    norm_num
  have hx : z ≤ a := le_mul_of_one_le_right hz.le (one_le_pow₀ (by linarith : 1 ≤ 1+u))
  change _ ≤ b/(1+b)-a/(1+a)
  rw [div_sub_div _ _ (by positivity) (by positivity),le_div_iff₀ (by positivity)]
  unfold lead
  linarith only [he,mul_le_mul_of_nonneg_right hx hu.le,
    mul_le_mul_of_nonneg_right hc (mul_pos hz hu).le]

theorem upper_heat (hr : Regime p u z) (k : ℕ) (hk : k ≤ 6) :
    let a := z*(1+u)^k
    let b := z*(1+u)^(k+1)
    b/(1+b) - a/(1+a) ≤ δ p u z := by
  let a := z*(1+u)^k
  let b := z*(1+u)^(k+1)
  have hu := hr.interaction
  have hz := hr.occupied
  have hp := sub_nonneg.mpr hr.prob
  have hd := (budget hr).1
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have he : b = a*(1+u) := by unfold a b;rw [pow_succ,mul_assoc]
  have hx : z ≤ a := le_mul_of_one_le_right hz.le (one_le_pow₀ (by linarith : 1 ≤ 1+u))
  have h0 : 1 ≤ (1-p)*(1+a) := by
    have hp' := hr.lower
    linarith only [hp',mul_le_mul_of_nonneg_left hx hp]
  have hc : (1-p)*(a*u) ≤ δ p u z := by
    have hv : (1+u)^k ≤ (1+4*u)^6 :=
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1+u) hk).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) _)
    apply le_trans _ (budget hr).2.2.2.2
    unfold a
    linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ (1-p)*z*u by positivity)]
  change b/(1+b)-a/(1+a) ≤ _
  rw [div_sub_div _ _ (by positivity) (by positivity),div_le_iff₀ (by positivity)]
  linarith only [he,mul_le_mul_of_nonneg_right h0 (show 0 ≤ a*u by positivity),
    mul_le_mul_of_nonneg_right hc (show 0 ≤ 1+a by positivity),
    show 0 < b*(1+a)*δ p u z by positivity]

end DiagonalStrict
#print axioms DiagonalStrict.budget
#print axioms DiagonalStrict.lower_heat
#print axioms DiagonalStrict.upper_heat
