import CloseFlatWindow

/-! The finite pressure price of a shell of radius L is its area
raised to n/L. Choosing the largest L allowed by the torus fold gives
degree four, in addition to the three volume powers. -/
noncomputable section
namespace FieldParity.Local.Zero
open Real FieldTower
variable {κ : ℝ} {n : ℕ}

def torusRadius (n : ℕ) := (n-3)/2 - 1

theorem torus_scale (hn : 15 ≤ n) :
    2*(torusRadius n + 2) < n ∧ 6 ≤ (torusRadius n:ℝ)+1 ∧
    (n:ℝ) ≤ 2*((torusRadius n:ℝ)+1) + 4 ∧
    24*((torusRadius n:ℝ)+1)^2 + 2 ≤ 6*(n:ℝ)^2 := by
  unfold torusRadius
  have h : 2*((↑((n-3)/2 - 1:ℕ):ℝ)+1)+3 ≤ n := by
    exact_mod_cast (show 2*((n-3)/2-1+1)+3 ≤ n by omega)
  refine ⟨by omega,?_,?_,?_⟩
  · exact_mod_cast (show 6 ≤ (n-3)/2-1+1 by omega)
  · exact_mod_cast (show n ≤ 2*((n-3)/2-1+1)+4 by omega)
  · have hs := pow_le_pow_left₀ (by positivity) h 2
    nlinarith

theorem torus_residue {L : ℝ} (hl : 6 ≤ L) :
    4 * log (24*L^2+2) ≤ 2 * L * log 10 := by
  have hp : 0 < L := by linarith
  have hb : 1 ≤ log 30 := (le_log_iff_exp_le (by norm_num)).mpr (by linarith [exp_one_lt_d9])
  have hc := log_le_log (show (0:ℝ) < 30^2 by norm_num) (show (30:ℝ)^2 ≤ 10^3 by norm_num)
  rw [log_pow,log_pow] at hc
  push_cast at hc
  have he : log (5*L) ≤ (L/6)*log 30 := by
    have hr := log_le_sub_one_of_pos (show 0 < L/6 by positivity)
    rw [show 5*L = 30*(L/6) by ring,log_mul (by norm_num) (by positivity)]
    linarith only [hr,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hb)]
  have hu := log_le_log (show 0 < 24*L^2+2 by positivity)
    (show 24*L^2+2 ≤ (5*L)^2 by nlinarith)
  rw [log_pow] at hu
  push_cast at hu
  linarith only [he,hu,mul_le_mul_of_nonneg_left hc hp.le]

theorem torus_width (hn : 15 ≤ n) :
    shellWidth (torusRadius n) * n ≤ log ((60*(n:ℝ)^2)^2) := by
  obtain ⟨_,hl,hu,ha⟩ := torus_scale hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let L := (torusRadius n:ℝ)+1
  have hp : 0 < L := by unfold L; positivity
  have hx : 0 ≤ log (24*L^2+2) := log_nonneg (by nlinarith [sq_nonneg L])
  have hh := log_le_log (show 0 < 24*L^2+2 by positivity) ha
  have hb : (n:ℝ) ≤ 2*L+4 := hu
  rw [log_pow,show 60*(n:ℝ)^2 = 10 * (6*(n:ℝ)^2) by ring,
    log_mul (by norm_num) (by positivity)]
  change log (24*L^2+2) / L * n ≤ _
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hb hx,
    mul_le_mul_of_nonneg_right hh hp.le,torus_residue (L:=L) hl]

theorem pressure_seven (hk : 0 < κ) (hn : 15 ≤ n) :
    exp (-axial hk*n) / (28800 * (n:ℝ)^7) ≤ base κ 0 n - FieldTower.bulk κ 0 := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [show 28800 * (n:ℝ)^7 = 8 * (n:ℝ)^3 * (60*(n:ℝ)^2)^2 by ring]
  apply le_trans _ (torus_pressure_floor hk (torus_scale hn).1)
  have hh : shellEstimate κ (torusRadius n) ≤ axial hk := (shell_interval hk _).1
  rw [div_mul_eq_div_div_swap,←exp_log (show 0 < (60*(n:ℝ)^2)^2 by positivity),←exp_sub]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply exp_le_exp.mpr
  linarith only [torus_width hn,mul_le_mul_of_nonneg_right hh hp.le]

theorem pressure_seven_massless (hk : 0 < κ) (hn : 15 ≤ n) (hs : ¬ Summable (two κ 0)) :
    1 / (28800 * (n:ℝ)^7) ≤ base κ 0 n - FieldTower.bulk κ 0 := by
  have hz : axial hk = 0 := le_antisymm
    (le_of_not_gt (fun hp => hs ((axial_iff_summable hk).mp hp))) (axial_nonneg hk)
  simpa only [hz,neg_zero,zero_mul,exp_zero] using pressure_seven hk hn

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.torus_width
#print axioms FieldParity.Local.Zero.pressure_seven
#print axioms FieldParity.Local.Zero.pressure_seven_massless
