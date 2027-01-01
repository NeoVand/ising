import MassMix
import MassLattice
open Finset Filter Topology Real
noncomputable section
namespace Spin

/-! # The axial mass in the infinite plus phase

The definition uses normalized covariances of occupation variables,
identical to normalized covariances of ±1 spins. -/

def axialMass (u z : ℝ) := sInf ((fun k : ℕ => -log (axial u z k) / k) '' Set.Ici 1)

variable {p u z : ℝ}

theorem axis_height (i j : Site) (h : j ∈ cubic.adj i) :
    i.1.natAbs ≤ j.1.natAbs + 1 := by
  obtain ⟨a,ha,rfl⟩ := mem_map.mp h
  change i.1.natAbs ≤ (i.1 + a.1).natAbs + 1
  simp only [steps3,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only <;> omega

theorem axial_upper (hr : Regime p u z) (k : ℕ) : axial u z k ≤ (1/2:ℝ)^k := by
  rw [axial,bulkRho,div_le_iff₀ (bulk_cov_pos _ hr.interaction.le hr.occupied _)]
  exact bulk_decay cubic hr (axis 0) (fun i => i.1.natAbs) rfl axis_height k (axis k)
    (by simp [axis])

theorem axial_bounded (hr : Regime p u z) :
    BddBelow (Set.range (fun n : ℕ => -log (axial u z n) / n)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (neg_nonneg.mpr (log_nonpos (axial_pos hr n).le
    ((axial_upper hr n).trans (pow_le_one₀ (by norm_num) (by norm_num))))) (by positivity)

theorem mass_limit (hr : Regime p u z) :
    Tendsto (fun n : ℕ => -log (axial u z n) / n) atTop (𝓝 (axialMass u z)) := by
  simpa only [Subadditive.lim,axialMass] using
    (axial_subadditive hr).tendsto_lim (axial_bounded hr)

theorem mass_lower (hr : Regime p u z) : log 2 ≤ axialMass u z := by
  apply ge_of_tendsto (mass_limit hr)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh := log_le_log (axial_pos hr n) (axial_upper hr n)
  rw [log_pow,one_div,log_inv] at hh
  rw [le_div_iff₀ (by positivity : (0:ℝ) < n)]
  linarith

theorem mass_pos (hr : Regime p u z) : 0 < axialMass u z :=
  (log_pos (by norm_num : (1:ℝ) < 2)).trans_le (mass_lower hr)

theorem axial_envelope (hr : Regime p u z) (n : ℕ) :
    axial u z n ≤ exp (-axialMass u z * n) := by
  by_cases h : n = 0
  · simpa [h] using axial_upper hr 0
  have hh : axialMass u z ≤ -log (axial u z n) / n := by
    simpa only [Subadditive.lim,axialMass] using
      (axial_subadditive hr).lim_le_div (axial_bounded hr) h
  rw [le_div_iff₀ (by positivity : (0:ℝ) < n)] at hh
  exact (log_le_iff_le_exp (axial_pos hr n)).mp (by linarith)

theorem bulk_threshold (hr : Regime p u z) : lead p u z/2 ≤ exp (-axialMass u z) := by
  simpa using (axial_lower hr 1).trans (axial_envelope hr 1)

end Spin

#print axioms Spin.axis_height
#print axioms Spin.axial_upper
#print axioms Spin.axial_bounded
#print axioms Spin.mass_limit
#print axioms Spin.mass_lower
#print axioms Spin.mass_pos
#print axioms Spin.axial_envelope
#print axioms Spin.bulk_threshold
