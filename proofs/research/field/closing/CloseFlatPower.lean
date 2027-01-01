import CloseFlat
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Remove the extra polynomial penalty from rounding the shell radius.
The six residual layers cost a bounded factor independent of n and κ. -/
noncomputable section
namespace FieldParity.Local.Zero
open Real FieldTower
variable {κ : ℝ} {n : ℕ}

theorem flat_residue {L : ℝ} (hl : 3 ≤ L) :
    6 * log (24*L^2+2) ≤ 4 * L * log 15 := by
  have hp : 0 < L := by linarith
  have hb : 1 ≤ log 15 := (le_log_iff_exp_le (by norm_num)).mpr (by linarith [exp_one_lt_d9])
  have he : log (5*L) ≤ (L/3)*log 15 := by
    have hr := log_le_sub_one_of_pos (show 0 < L/3 by positivity)
    rw [show 5*L = 15*(L/3) by ring,log_mul (by norm_num) (by positivity)]
    linarith only [hr,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hb)]
  have hu := log_le_log (show 0 < 24*L^2+2 by positivity)
    (show 24*L^2+2 ≤ (5*L)^2 by nlinarith)
  rw [log_pow] at hu
  push_cast at hu
  linarith

theorem flat_power (hn : 15 ≤ n) :
    shellWidth (flatRadius n) * n ≤ log ((30*(n:ℝ)^2)^4) := by
  obtain ⟨_,hl,hu,ha⟩ := flat_scale hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let L := (flatRadius n:ℝ)+1
  have hp : 0 < L := by unfold L; positivity
  have hx : 0 ≤ log (24*L^2+2) := log_nonneg (by nlinarith [sq_nonneg L])
  have hh := log_le_log (show 0 < 24*L^2+2 by positivity) ha
  have hb : (n:ℝ) ≤ 4*L+6 := hu
  rw [log_pow,show 30*(n:ℝ)^2 = 15 * (2*(n:ℝ)^2) by ring,
    log_mul (by norm_num) (by positivity)]
  change log (24*L^2+2) / L * n ≤ _
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hb hx,
    mul_le_mul_of_nonneg_right hh hp.le,flat_residue (L:=L) hl]

theorem pressure_lower_power (hk : 0 < κ) (hn : 15 ≤ n) :
    exp (-axial hk*n) / (6480000 * (n:ℝ)^11) ≤ base κ 0 n - FieldTower.bulk κ 0 := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [show 6480000 * (n:ℝ)^11 = 8 * (n:ℝ)^3 * (30*(n:ℝ)^2)^4 by ring]
  exact pressure_from_width hk (flat_scale hn).1 (by positivity) (flat_power hn)

theorem pressure_massless (hk : 0 < κ) (hn : 15 ≤ n) (hs : ¬ Summable (two κ 0)) :
    1 / (6480000 * (n:ℝ)^11) ≤ base κ 0 n - FieldTower.bulk κ 0 := by
  have hz : axial hk = 0 := le_antisymm
    (le_of_not_gt (fun hp => hs ((axial_iff_summable hk).mp hp))) (axial_nonneg hk)
  simpa only [hz,neg_zero,zero_mul,exp_zero] using pressure_lower_power hk hn

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.flat_power
#print axioms FieldParity.Local.Zero.pressure_lower_power
#print axioms FieldParity.Local.Zero.pressure_massless
