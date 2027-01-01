import RefinePerron
/-! The remaining powers after one maximizing mode is removed are
nonnegative. Their sum of squares is at most their squared sum. -/
noncomputable section
open Real Finset IsingBand FieldBand
open scoped Classical
namespace MomentInterval

theorem sharp_anti {s u t : ℝ} (hs : 0 ≤ s) (hu : s ≤ u)
    (ht : 0 ≤ t) (hsq : t ≤ s^2) : sharp u t ≤ sharp s t := by
  have hh := ratio_le_sharp hs hsq
  have ha := (div_nonneg ht hs).trans hh
  have he : sharp s t ≤ s := sharp_le hs le_rfl (by rwa [← sq]) (by simpa using hsq)
  refine sharp_le ha (he.trans hu) ?_ ?_
  · apply le_trans _ (mul_le_mul_of_nonneg_left hu ha)
    rcases hs.eq_or_lt with h | h
    · rw [← h] at hsq ⊢
      simpa using hsq
    exact (div_le_iff₀ h).mp hh
  · exact (sharp_remainder s t).trans (add_le_add le_rfl
      (pow_le_pow_left₀ (sub_nonneg.mpr he) (sub_le_sub hu le_rfl) 2))

variable {n : ℕ} [NeZero n] (S : Spectrum n) {lam : ℝ} (hlam : 0 < lam)
    (hv : ∀ i ∈ S.modes, S.val i ≤ 1)

omit [NeZero n] in
theorem sector_remainder (q : Mom n) :
    moment S q (2*n) ≤ (S.rho q^n)^2 + (moment S q n-S.rho q^n)^2 := by
  let E := (sector S q).erase (S.pick q)
  have hr : moment S q n - S.rho q^n = ∑ i ∈ E, S.val i ^ n :=
    (sum_erase_eq_sub (f := fun i => S.val i^n) (in_sector S q)).symm
  rw [hr, moment,← add_sum_erase _ _ (in_sector S q)]
  apply add_le_add
  · exact le_of_eq (by rw [← pow_mul,mul_comm n];rfl)
  · rw [sq,sum_mul]
    apply sum_le_sum
    intro i hi
    have hn j (hj : j ∈ E) := pow_nonneg (S.nonneg j
      (mem_filter.mp (mem_of_mem_erase hj)).1) n
    rw [two_mul,pow_add]
    exact mul_le_mul_of_nonneg_left (single_le_sum hn hi) (hn i hi)

def sPlus (z : Mom n → ℕ → ℝ) (l : ℝ) (q : Mom n) :=
  z q n / l - delta q

def tMinus (z : Mom n → ℕ → ℝ) (q : Mom n) :=
  tLower (z q (2*n)) (z 0 (4*n)) (delta q)

def bLow (z : Mom n → ℕ → ℝ) (l : ℝ) (q : Mom n) :=
  sharp (sPlus z l q) (tMinus z q)

def bHigh (z : Mom n → ℕ → ℝ) (l : ℝ) (q : Mom n) :=
  min (sPlus z l q) (√(z q (2*n)/l^2-delta q))

theorem delta_nonneg (q : Mom n) : 0 ≤ delta q := by unfold delta; split <;> simp

include hlam hv in
theorem raw_bounds {l : ℝ} (hl : 0 < l) (hlx : l ≤ lam^n) (q : Mom n) :
    moment S q n ≤ sPlus (Z S lam) l q ∧
    tMinus (Z S lam) q ≤ moment S q (2*n) ∧
    moment S q (2*n) ≤ (Z S lam) q (2*n)/l^2 - delta q := by
  obtain ⟨_,_,_,hh,_⟩ := tightened S hlam hv
  have hx := pow_pos hlam n
  have hs := add_nonneg (mom_nonneg S q n) (delta_nonneg q)
  have ht := add_nonneg (mom_nonneg S q (2*n)) (delta_nonneg q)
  have hz : Z S lam q (2*n) = (lam^n)^2*(moment S q (2*n)+delta q) := by
    rw [Z,mul_comm 2 n,pow_mul]
  refine ⟨?_,?_,?_⟩
  · rw [sPlus,le_sub_iff_add_le,le_div_iff₀ hl,Z,mul_comm]
    exact mul_le_mul_of_nonneg_right hlx hs
  · rw [tMinus,tLower,max_le_iff,hz,sub_le_iff_le_add,div_le_iff₀ (pow_pos (hx.trans_le hh) _),
      mul_comm (moment S q _+delta q)]
    exact ⟨mom_nonneg _ _ _,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hh _) ht⟩
  · rw [le_sub_iff_add_le,le_div_iff₀ (pow_pos hl _),hz,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le hlx _) ht

include hlam hv in
theorem refined_sector {l : ℝ} (hl : 0 < l) (hlx : l ≤ lam^n) (q : Mom n) :
    bLow (Z S lam) l q ≤ S.rho q^n ∧ S.rho q^n ≤ bHigh (Z S lam) l q := by
  obtain ⟨hu,hv',ht⟩ := raw_bounds S hlam hv hl hlx q
  have ha : 0 ≤ S.rho q^n := pow_nonneg (S.nonneg _ (S.pick_mem q)) _
  have hs : S.rho q^n ≤ moment S q n := single_le_sum (f := fun i => S.val i^n)
    (fun i hi => pow_nonneg (S.nonneg i (mem_filter.mp hi).1) _) (in_sector S q)
  refine ⟨sharp_le ha (hs.trans hu) (hv'.trans ((FieldBand.bound _ _).trans
    (mul_le_mul_of_nonneg_left hu ha))) ?_,
    le_min (hs.trans hu) (le_sqrt_of_sq_le ((square_max _ _).trans ht))⟩
  exact hv'.trans ((sector_remainder S q).trans (add_le_add le_rfl
    (pow_le_pow_left₀ (sub_nonneg.mpr hs) (sub_le_sub hu le_rfl) 2)))

end MomentInterval
#print axioms MomentInterval.sharp_anti
#print axioms MomentInterval.sector_remainder
#print axioms MomentInterval.delta_nonneg
#print axioms MomentInterval.raw_bounds
#print axioms MomentInterval.refined_sector

