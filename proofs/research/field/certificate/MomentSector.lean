import MomentInterval
noncomputable section
open Real Finset IsingBand FieldBand
open scoped Classical
namespace MomentInterval
variable {n : ℕ} [NeZero n]
def delta (q : Mom n) : ℝ := if q = 0 then 1 else 0

def Z (S : Spectrum n) (lam : ℝ) (q : Mom n) (t : ℕ) :=
  lam^t * (moment S q t + delta q)

def lower (z : Mom n → ℕ → ℝ) (q : Mom n) :=
  bottom (z q n) (z q (2*n)) (z 0 (2*n)) (z 0 (4*n)) (delta q)
def upper (z : Mom n → ℕ → ℝ) (q : Mom n) :=
  top (z q n) (z q (2*n)) (z 0 (2*n)) (z 0 (4*n)) (delta q)

variable (S : Spectrum n) {lam : ℝ} (hlam : 0 < lam)
    (hv : ∀ i ∈ S.modes, S.val i ≤ 1)

omit [NeZero n] in
theorem mom_nonneg (q : Mom n) (t : ℕ) : 0 ≤ moment S q t := by
  exact sum_nonneg (fun i hi => pow_nonneg (S.nonneg i (mem_filter.mp hi).1) _)

include hlam hv in
theorem ground :
    0 < Z S lam 0 (2*n) ∧ (lam^n)^4 ≤ Z S lam 0 (4*n) ∧
    Z S lam 0 (4*n) ≤ (lam^n)^2 * Z S lam 0 (2*n) := by
  have h2 := mom_nonneg S 0 (2*n)
  have h4 := mom_nonneg S 0 (4*n)
  simp only [Z,delta,↓reduceIte]
  rw [mul_comm 2 n, mul_comm 4 n, pow_mul,pow_mul]
  refine ⟨mul_pos (pow_pos (pow_pos hlam _) _) (by rw [mul_comm n]; linarith), ?_,?_⟩
  · rw [mul_comm n]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  · rw [← mul_assoc,← pow_add,show 2+2=4 by rfl]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_comm n 4,mul_comm n 2]
    exact add_le_add_left (decrease S hv 0) _

include hlam hv in
theorem sector_interval (q : Mom n) :
    lower (Z S lam) q ≤ S.rho q ^ n ∧ S.rho q ^ n ≤ upper (Z S lam) q := by
  obtain ⟨hu,hm,hM⟩ := ground S hlam hv
  have ha := S.nonneg _ (S.pick_mem q)
  refine bounds (pow_pos hlam n) hu hm hM (pow_nonneg ha _) ?_ ?_
    (square_max S q) (bound S q) rfl ?_
  · unfold delta
    split <;> norm_num
  · exact single_le_sum (f := fun i => S.val i ^ n)
      (fun i hi => pow_nonneg (S.nonneg i (mem_filter.mp hi).1) _) (in_sector S q)
  · rw [Z,mul_comm 2 n,pow_mul]

def floorP (z : Mom n → ℕ → ℝ) :=
  (log (lo (z 0 (2*n)) (z 0 (4*n))) - 2 * ∑ q, upper z q)/(n:ℝ)^3
def ceilingP (z : Mom n → ℕ → ℝ) :=
  (log (hi (z 0 (4*n))) - 2 * ∑ q, lower z q)/(n:ℝ)^3

include hlam hv in
theorem interval :
    let z := Z S lam
    let p := (log (lam^n) - 2*S.band n)/(n:ℝ)^3
    floorP z ≤ p ∧ p ≤ ceilingP z := by
  obtain ⟨hu,hm,hM⟩ := ground S hlam hv
  obtain ⟨hh,hlo,hhi⟩ := perron (pow_pos hlam n) hu hm hM
  have lb : (∑ q, lower (Z S lam) q) ≤ S.band n :=
    sum_le_sum (fun q _ => (sector_interval S hlam hv q).1)
  have ub : S.band n ≤ ∑ q, upper (Z S lam) q :=
    sum_le_sum (fun q _ => (sector_interval S hlam hv q).2)
  exact ⟨div_le_div_of_nonneg_right (sub_le_sub (log_le_log hh hlo)
    (mul_le_mul_of_nonneg_left ub (by norm_num))) (by positivity),
    div_le_div_of_nonneg_right (sub_le_sub (log_le_log (pow_pos hlam _) hhi)
    (mul_le_mul_of_nonneg_left lb (by norm_num))) (by positivity)⟩

end MomentInterval
#print axioms MomentInterval.ground
#print axioms MomentInterval.sector_interval
#print axioms MomentInterval.interval
