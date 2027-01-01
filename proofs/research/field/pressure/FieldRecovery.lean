import FieldEstimator
import FieldBand

/-! From finite sector moment errors and the shifted-box asymptotics to
the pressure estimator. No overlap or spectral gap in the input. -/
noncomputable section
open Finset Filter Real IsingBand Spin
namespace FieldBand
variable {n : ℕ} (S : Spectrum n)

theorem trace_sectors (t : ℕ) : S.trace t = ∑ q, moment S q t := by
  classical
  unfold Spectrum.trace moment sector
  simp only [sum_filter]
  rw [sum_comm]
  simp

theorem add_errors {f g : Mom n → ℝ} {r : ℝ} (h : ∀ q, |f q - g q| ≤ r) :
    |∑ q, f q - ∑ q, g q| ≤ (n:ℝ)^2*r := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun q _ => h q)).trans ?_)
  simp [Mom,sq]

theorem recover {p v P cyl r e : ℝ} {L : Mom n → ℝ}
    (ht : v*(p-cyl) = log (1+S.trace n))
    (hp : |v*(p-P)-3*∑ q, L q| ≤ 4*e)
    (hr : 0 ≤ r) (h₁ : ∀ q, |moment S q n - L q| ≤ r)
    (h₂ : ∀ q, |moment S q (2*n) - L q^2| ≤ r^2) :
    |v*(cyl-P)-2*S.band n| ≤ 4*e + 3*(n:ℝ)^2*r + (S.trace n)^2 := by
  have hb : |S.band n - ∑ q, L q| ≤ (n:ℝ)^2*r := by
    apply add_errors
    exact fun q => (maximal S q hr (h₁ q) (h₂ q)).1
  have hu := add_errors h₁
  rw [← trace_sectors] at hu
  obtain ⟨_,hh,hk⟩ := IsingBand.log_error (S.trace_nonneg n)
  rw [abs_le] at hp hb hu ⊢
  constructor <;> linarith only [ht, hp, hb, hu, hh, hk, sq_nonneg (S.trace n)]


/-- A crude trace estimate follows from the first sector moment and the
zeroth shift. No short-time trace hypothesis is needed. -/
theorem trace_small {κ h a b : ℝ} {S : ∀ k, Spectrum k} {L : ∀ k, Mom k → ℝ}
    (hab : a ≤ b) (hb : b < 2*a)
    (hfit : FieldTower.Rings κ h a b (fun k => ∑ q, L k q))
    (h₁ : ∀ᶠ k in atTop, ∀ q, |moment (S k) q k - L k q| ≤ rate b k) :
    ∀ᶠ k in atTop, (S k).trace k ^ 2 ≤ rate b k := by
  filter_upwards [hfit,h₁,cube_cost (show 0 < 4*(a-b/2) by linarith),
    eventually_ge_atTop 2] with k hf h1 hc hk
  have hi := (abs_le.mp (add_errors h1)).2
  rw [← trace_sectors] at hi
  have hf' : ∑ q, L k q ≤ rate a k := by
    have hu := hf.q₀.2
    have hw := (abs_le.mp hf.approx₀).1
    unfold rate
    unfold IsingTower.scale at hu hw
    have h := rate_anti hab k
    unfold rate at h
    linarith
  have hn : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have h3 : 1+(k:ℝ)^2 ≤ (k:ℝ)^3 := by
    nlinarith [mul_nonneg (sq_nonneg (k:ℝ)) (sub_nonneg.mpr hn)]
  have hs : (S k).trace k ≤ rate (b/2) k := by
    calc
      _ ≤ (1+(k:ℝ)^2)*rate a k := by
        linarith [mul_le_mul_of_nonneg_left (rate_anti hab k) (sq_nonneg (k:ℝ))]
      _ ≤ exp (4*(a-b/2)/4*k)*rate a k :=
        mul_le_mul_of_nonneg_right (h3.trans hc) (rate_pos _ _).le
      _ = _ := by unfold rate; rw [← exp_add]; congr 1; ring
  refine (pow_le_pow_left₀ ((S k).trace_nonneg k) hs 2).trans_eq ?_
  unfold rate
  rw [sq,← exp_add]
  congr 1
  ring

theorem from_moments {κ h a b : ℝ} {S : ∀ k, Spectrum k}
    {L : ∀ k, Mom k → ℝ} {cyl : ℕ → ℝ}
    (ha : 0 < a) (hb : b < 2*a)
    (hfit : FieldTower.Rings κ h a b (fun k => ∑ q, L k q))
    (hs : ∀ᶠ k : ℕ in atTop, ∀ [NeZero k],
      (k:ℝ)^3 * (cubePressure k κ h - cyl k) = log (1 + (S k).trace k))
    (hab : a ≤ b)
    (h₁ : ∀ᶠ k : ℕ in atTop, ∀ q, |moment (S k) q k - L k q| ≤ rate b k)
    (h₂ : ∀ᶠ k : ℕ in atTop, ∀ q, |moment (S k) q (2*k) - L k q^2| ≤ (rate b k)^2) :
    ∀ᶠ k : ℕ in atTop, |(cyl k - 2*(S k).band k/(k:ℝ)^3) - FieldTower.bulk κ h| ≤
      8 * rate b k / k := by
  filter_upwards [FieldTower.from_rings ha hb hfit,hs,trace_small hab hb hfit h₁,h₁,h₂,eventually_ge_atTop 1]
    with k hp ht hz h1 h2 hk
  let _ : NeZero k := ⟨by omega⟩
  have hq : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have hr : 0 ≤ rate b k := (sq_nonneg _).trans hz
  have he := recover (S k) ht hp hr h1 h2
  have hw := mul_le_mul_of_nonneg_right (one_le_pow₀ hq (n:=2)) hr
  apply le_of_mul_le_mul_left _ (pow_pos hk0 3)
  conv_lhs => rw [← abs_of_pos (pow_pos hk0 3),← abs_mul,abs_of_pos (pow_pos hk0 3)]
  rw [show (k:ℝ)^3*((cyl k - 2*(S k).band k/(k:ℝ)^3)-FieldTower.bulk κ h) =
    (k:ℝ)^3*(cyl k-FieldTower.bulk κ h) - 2*(S k).band k by field_simp; ring]
  apply he.trans
  rw [show (k:ℝ)^3*(8*rate b k/k) = 8*(k:ℝ)^2*rate b k by field_simp]
  linarith only [hz,hw]
end FieldBand
#print axioms FieldBand.trace_sectors
#print axioms FieldBand.add_errors
#print axioms FieldBand.recover
#print axioms FieldBand.from_moments
#print axioms FieldBand.trace_small
