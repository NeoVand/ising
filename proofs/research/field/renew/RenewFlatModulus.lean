import RenewFlatUniform
import CloseFlatSeven

/-! A finite absolute error bound for the nth root, uniform even
when the axial mass is arbitrarily large or vanishes. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}
open FieldTower FieldGlue.Box WindingBand IsingBand
variable {a : ℝ} {t n m r : ℕ}

theorem exp_slope {x y : ℝ} :
    exp (-x) - exp (-y) ≤ exp (-x) * (y-x) := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (x-y)) (exp_pos (-x)).le
  rw [←exp_add,show -x+(x-y) = -y by ring] at h
  linarith only [h]

theorem root_modulus_aux {N M R B : ℝ} (hN : 15 ≤ N) (hM : 0 ≤ M)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hl : (N-4)*M - B ≤ R*N)
    (hu : R*N ≤ N*M + B) :
    |exp (-R) - exp (-M)| ≤ (4+B)/N := by
  let y := (N-4)*M/N
  have hp : 0 < N := by linarith
  have hy : y*N = (N-4)*M := div_mul_cancel₀ _ hp.ne'
  have hv : M/2 ≤ y := by
    apply (mul_le_mul_iff_left₀ hp).mp
    linarith only [hy,mul_le_mul_of_nonneg_right hN hM,hM]
  have hm : exp (-y) * M ≤ 1 := by
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
    rcases hM.eq_or_lt with he|he
    · rw [←he]; exact (exp_pos _).le
    have h := log_le_sub_one_of_pos (show 0 < M/2 by positivity)
    rw [log_div he.ne' (by norm_num)] at h
    apply (log_le_iff_le_exp he).mp
    linarith only [hv,h,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have shift : (exp (-y) - exp (-M))*N ≤ 4 := by
    apply (mul_le_mul_of_nonneg_right (exp_slope (x:=y) (y:=M)) hp.le).trans
    linarith only [hm,congrArg (fun z => exp (-y) * z) hy]
  have step {x z : ℝ} (hx : 0 ≤ x) (hz : (z-x)*N ≤ B) :
      (exp (-x)-exp (-z))*N ≤ B := by
    apply (mul_le_mul_of_nonneg_right exp_slope hp.le).trans
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hz (exp_pos _).le).trans
      (mul_le_of_le_one_left hB (exp_le_one_iff.mpr (neg_nonpos.mpr hx)))
  rw [le_div_iff₀ hp,←abs_of_nonneg hp.le,←abs_mul,abs_le]
  constructor
  · linarith only [step (z:=R) hM (by linarith only [hu])]
  linarith only [step (z:=y) hR (by linarith only [hl,hy]),shift]

theorem pressure_root_modulus (hk : 0 < κ) (hn : 15 ≤ n) :
    |(base κ 0 n - FieldTower.bulk κ 0) ^ (1/(n:ℝ)) - exp (-axial hk)| ≤
      (4 + log (28800*(n:ℝ)^7)) / n := by
  have hp : 15 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht : 0 < (n:ℝ) := by linarith
  have hl := pressure_seven hk hn
  have hu := (pressure_flat7 hk (show 5 ≤ n by omega)).2
  have hq := lt_of_lt_of_le (by positivity) hl
  have h₁ := log_le_log hq (hu.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by norm_num : (4704:ℝ) ≤ 28800) (by positivity : 0 ≤ (n:ℝ)^7)) (exp_pos _).le))
  have h₂ := log_le_log (by positivity) hl
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp] at h₁
  rw [log_div (exp_pos _).ne' (by positivity),log_exp] at h₂
  have hr : 0 ≤ -log (base κ 0 n - FieldTower.bulk κ 0) / n :=
    div_nonneg (neg_nonneg.mpr (log_nonpos hq.le (pressure_unit hk (by omega)).2)) ht.le
  have hB : 0 ≤ log (28800*(n:ℝ)^7) :=
    log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith)))
  rw [Real.rpow_def_of_pos hq,show ∀ x : ℝ, x * (1/(n:ℝ)) = -(-x/n) by intro x; ring]
  apply root_modulus_aux hp (axial_nonneg hk) hr hB
  · rw [div_mul_cancel₀ _ ht.ne']
    unfold axial
    linarith only [h₁]
  rw [div_mul_cancel₀ _ ht.ne']
  linarith only [h₂]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.pressure_root_modulus
