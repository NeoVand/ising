import RenewSharpLower

/-! An elementary finite-volume estimator of the infinite-volume
inverse correlation length, with a deterministic interval at every
positive side radius. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}

def shellEstimate (κ : ℝ) (r : ℕ) :=
  -log (∑ z ∈ shell r, test κ r z) / ((r:ℝ)+1)

def shellWidth (r : ℕ) := log (24*((r:ℝ)+1)^2+2) / ((r:ℝ)+1)

theorem shell_positive (hk : 0 < κ) (r : ℕ) :
    0 < ∑ z ∈ shell r, test κ r z :=
  (exp_pos _).trans_le (sharp_lower hk r)

theorem shell_interval (hk : 0 < κ) (r : ℕ) :
    shellEstimate κ r ≤ lengthRate hk (le_refl 0) (axis 0) ∧
    lengthRate hk (le_refl 0) (axis 0) ≤ shellEstimate κ r + shellWidth r := by
  have hl := log_le_log (exp_pos _) (sharp_lower hk r)
  have hu := log_le_log (shell_positive hk r) (sharp_area hk r)
  rw [log_exp] at hl
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp] at hu
  unfold shellEstimate shellWidth
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hl]
  rw [← add_div,le_div_iff₀ (by positivity)]
  linarith only [hu]

theorem shell_limit (hk : 0 < κ) :
    Tendsto (shellEstimate κ) atTop (𝓝 (lengthRate hk (le_refl 0) (axis 0))) := by
  apply tendsto_order.2
  constructor
  · intro t ht
    obtain ⟨b,hb,hb'⟩ := exists_between ht
    filter_upwards [sharp_pass hk hb'] with r hr
    have he := log_le_log (shell_positive hk r) hr
    rw [log_exp] at he
    apply hb.trans_le
    rw [shellEstimate,le_div_iff₀ (by positivity)]
    linarith only [he]
  intro t ht
  exact Eventually.of_forall fun r => ((shell_interval hk r).1).trans_lt ht

theorem axial_iff_summable (hk : 0 < κ) :
    0 < lengthRate hk (le_refl 0) (axis 0) ↔ Summable (two κ 0) := by
  rw [criterion hk.le]
  constructor
  · intro hm
    obtain ⟨b,hb,hb'⟩ := exists_between hm
    have ht : ∀ᶠ n : ℕ in atTop, 1 / b ≤ (n:ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    obtain ⟨r,hs,hr⟩ := ((sharp_pass hk hb').and ht).exists
    refine ⟨r,hs.trans (exp_le_exp.mpr ?_)⟩
    have he := (div_le_iff₀ hb).mp hr
    linarith
  rintro ⟨r,hr⟩
  apply test_strict hk hr
  intro h
  have := congrFun h 0
  simp [axis] at this

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.shell_interval
#print axioms FieldParity.Local.Zero.shell_limit
#print axioms FieldParity.Local.Zero.axial_iff_summable
