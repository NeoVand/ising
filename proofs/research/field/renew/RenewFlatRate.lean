import RenewFlat
import ZeroFiniteGap

/-! A pressure-rate estimate uniform in every positive coupling.
The normalization permits the axial mass to diverge at zero coupling.
No compact set of couplings and no lower bound on the mass are used. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}
open FieldTower FieldGlue.Box WindingBand IsingBand
variable {a : ℝ} {t n m r : ℕ}

def cubeRate (κ : ℝ) (n : ℕ) :=
  -log (base κ 0 n - FieldTower.bulk κ 0) / n

theorem rate_log_interval (hk : 0 < κ) (hn : 2*(2*(r+1)+1) < n) :
    let d := lengthRate hk (le_refl 0) (axis 0)
    0 ≤ cubeRate κ n ∧
    d - (4*d + log (4704*(n:ℝ)^7)) / n ≤ cubeRate κ n ∧
    cubeRate κ n ≤ d + shellWidth r + log (8*(n:ℝ)^3) / n := by
  let d := lengthRate hk (le_refl 0) (axis 0)
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl := pressure_floor hk hn
  have hu := (pressure_flat7 hk (show 5 ≤ n by omega)).2
  have hq := (show 0 < exp (-(shellEstimate κ r+shellWidth r)*n) / (8*(n:ℝ)^3)
    by positivity).trans_le hl
  have h₁ := log_le_log hq hu
  have h₂ := log_le_log (by positivity) hl
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp] at h₁
  rw [log_div (exp_pos _).ne' (by positivity),log_exp] at h₂
  refine ⟨div_nonneg (neg_nonneg.mpr (log_nonpos hq.le
    (pressure_unit hk (by omega)).2)) hp.le,?_,?_⟩
  · rw [cubeRate,le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
    linarith only [h₁]
  rw [cubeRate,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  linarith only [h₂,mul_le_mul_of_nonneg_right (shell_interval hk r).1 hp.le]

theorem log_cost_small {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, log (C*(n:ℝ)^k) ≤ ε * n := by
  filter_upwards [eventually_gt_atTop (0:ℕ),IsingTower.absorb (C:=C) hε k] with n hn hu
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [IsingTower.scale,neg_zero,zero_mul,exp_zero] at hu
  have hl := log_le_log (by positivity) hu
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp,log_one] at hl
  linarith only [hl]

theorem rate_relative {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {κ : ℝ} (hk : 0 < κ),
      let d := lengthRate hk (le_refl 0) (axis 0)
      |cubeRate κ n - d| ≤ ε * (1+d) := by
  obtain ⟨r,hr⟩ := (shell_width_small (half_pos hε)).exists
  have hs : ∀ᶠ n : ℕ in atTop, 4/ε ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop (2*(2*(r+1)+1)),hs,
    log_cost_small (show (0:ℝ)<4704 by norm_num) hε 7,
    log_cost_small (show (0:ℝ)<8 by norm_num) (half_pos hε) 3] with n hn ht h₁ h₂
  intro k hk
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 ≤ lengthRate hk (le_refl 0) (axis 0) :=
    by simpa using length_lower hk (le_refl 0) (axis 0)
  obtain ⟨_,hl,hu⟩ := rate_log_interval hk hn
  rw [abs_le]
  constructor
  · have h := (div_le_iff₀ hε).mp ht
    have hq := mul_le_mul_of_nonneg_right h hd
    rw [sub_le_comm,le_div_iff₀ hp] at hl
    apply (mul_le_mul_iff_left₀ hp).mp
    linarith only [h₁,hq,hl]
  have hl' := (div_le_iff₀ hp).mpr h₂
  linarith only [hu,hr,hl',mul_nonneg hε.le hd]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.rate_log_interval
#print axioms FieldParity.Local.Zero.rate_relative
