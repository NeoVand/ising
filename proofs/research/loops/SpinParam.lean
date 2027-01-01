import SpinOperator
import Mathlib.Algebra.Ring.GeomSum

open Finset Real IsingBand
noncomputable section
namespace Spin

/-! # Explicit regions in the physical parameters

The numerical cutoffs are sufficient conditions, with no optimality claim.
We use p = z/(1+z) at small coupling and p = 0 at large field. -/

def bond (κ : ℝ) := exp (4*κ) - 1
def activity (κ h : ℝ) := exp (-2*h-12*κ)
def radius (u : ℝ) := (1+4*u)^7
def err (p u z : ℝ) := 8 * (small ((1-p)*z-p) ((1-p)*z) u)^2
def lead (p u z : ℝ) := (1-p)*z*u*(1-p)

theorem small_formula (p b u : ℝ) : small (b-p) b u = b * radius u - p := by
  unfold small radius bump
  rw [show (1+4*u)^7 = (1+4*u)^6 * (1+4*u) by ring]
  ring

theorem bond_pos {κ : ℝ} (hκ : 0 < κ) : 0 < bond κ :=
  sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))

theorem radius_one {u : ℝ} (hu : 0 ≤ u) : 1 ≤ radius u := one_le_pow₀ (by linarith)

theorem radius_linear {u : ℝ} (hu : 0 ≤ u) (ht : u ≤ 1/100) :
    radius u - 1 ≤ 40*u := by
  have hh : 1 ≤ 1+4*u := by linarith
  have hbase : 1+4*u ≤ 26/25 := by linarith
  have h6 : (1+4*u)^6 ≤ (26/25:ℝ)^6 := pow_le_pow_left₀ (by positivity) hbase _
  have hh' (k : ℕ) (hk : k ≤ 6) : (1+4*u)^k ≤ (26/25:ℝ)^6 :=
    (pow_le_pow_right₀ hh hk).trans h6
  have hs : (∑ i ∈ range 7, (1+4*u)^i) ≤ 10 := by
    refine (sum_le_sum (g := fun _ => (26/25:ℝ)^6)
      fun i hi => hh' i (Nat.le_of_lt_succ (mem_range.mp hi))).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    norm_num
  unfold radius
  have he := geom_sum_mul (1+4*u) 7
  linarith only [he, mul_le_mul_of_nonneg_right hs hu]

structure Regime (p u z : ℝ) : Prop where
  nonneg : 0 ≤ p
  prob : p ≤ 1
  occupied : 0 < z
  interaction : 0 < u
  lower : p ≤ (1-p)*z
  budget : small ((1-p)*z-p) ((1-p)*z) u ≤ 1/5
  strict : 18 * err p u z < lead p u z

def large (u : ℝ) := u / (200 * (radius u)^2)

theorem large_field {u z : ℝ} (hu : 0 < u) (hz : 0 < z) (ht : z ≤ large u) :
    Regime 0 u z := by
  have hb : 0 < radius u := lt_of_lt_of_le zero_lt_one (radius_one hu.le)
  have hc : u ≤ radius u := by
    have hh := pow_le_pow_right₀ (show 1 ≤ 1+4*u by linarith) (show 1 ≤ 7 by decide)
    rw [pow_one] at hh
    unfold radius
    linarith
  unfold large at ht
  rw [le_div_iff₀ (by positivity)] at ht
  refine ⟨le_rfl, zero_le_one, hz, hu, by linarith, ?_, ?_⟩
  · rw [small_formula, sub_zero, sub_zero, one_mul]
    apply le_of_mul_le_mul_right _ hb
    linarith
  · unfold lead err
    rw [small_formula, sub_zero, sub_zero, one_mul, mul_one]
    linarith [mul_le_mul_of_nonneg_left ht hz.le, mul_pos hz hu]

def fieldCut (κ : ℝ) := |log (large (bond κ))|+1

theorem high_field_region {κ h : ℝ} (hκ : 0 < κ) (hh : fieldCut κ ≤ h) :
    Regime 0 (bond κ) (activity κ h) := by
  have hu := bond_pos hκ
  refine large_field hu (exp_pos _) ?_
  have hb : 0 < radius (bond κ) := lt_of_lt_of_le zero_lt_one (radius_one hu.le)
  have ht : 0 < large (bond κ) := div_pos hu (by positivity)
  unfold activity
  rw [← exp_log ht, exp_le_exp]
  unfold fieldCut at hh
  linarith [neg_le_abs (log (large (bond κ))), abs_nonneg (log (large (bond κ)))]

def base (z : ℝ) := z / (1+z)

theorem weak {u z : ℝ} (hu : 0 < u) (hz : 0 < z) (hz' : z ≤ 1)
    (ht : u < 1/250000) : Regime (base z) u z := by
  let p := base z
  have hp : 0 < p := div_pos hz (by positivity)
  have hp' : p ≤ 1/2 := by
    unfold p base
    rw [div_le_iff₀ (by positivity)]
    linarith
  have he : (1-p)*z = p := by unfold p base; field_simp; ring
  have hr := radius_linear hu.le (by linarith)
  have hd : small ((1-p)*z-p) ((1-p)*z) u ≤ 40*p*u := by
    rw [small_formula, he]
    linarith only [mul_le_mul_of_nonneg_left hr hp.le]
  have hpu := mul_le_mul_of_nonneg_right hp' hu.le
  refine ⟨hp.le, hp'.trans (by norm_num), hz, hu, he.ge, hd.trans (by linarith), ?_⟩
  change 18 * err p u z < lead p u z
  unfold lead err
  have hd0 : 0 ≤ small ((1-p)*z-p) ((1-p)*z) u :=
    small_pos (sub_nonneg.mpr he.ge) (hp.le.trans he.ge) hu.le
  have hsq := pow_le_pow_left₀ hd0 hd 2
  have hh : 144*(40*p*u)^2 < p*u*(1-p) := by
    have h : 230400*p*u < 1-p := by linarith
    linarith only [mul_lt_mul_of_pos_left h (mul_pos hp hu)]
  rw [he] at hsq ⊢
  linarith only [hh, hsq]

def couplingCut := log (1+1/250000) / 4

theorem cut_pos : 0 < couplingCut := div_pos (log_pos (by norm_num)) (by norm_num)

theorem weak_region {κ h : ℝ} (hκ : 0 < κ) (ht : κ < couplingCut) (hh : 0 ≤ h) :
    Regime (base (activity κ h)) (bond κ) (activity κ h) := by
  refine weak (bond_pos hκ) (exp_pos _) (exp_le_one_iff.mpr (by linarith)) ?_
  unfold bond
  have he : exp (4*κ) < exp (log (1+1/250000)) := by
    unfold couplingCut at ht
    apply exp_lt_exp.mpr
    linarith
  rw [exp_log (by norm_num)] at he
  linarith

variable {V T : Type} [DecidableEq V] [Fintype V] [DecidableEq T] [Fintype T]

theorem slab_perturbation (D : Slab V T) {p u z : ℝ} (hr : Regime p u z) :
    Perturbs (transfer D u z) (proj T p) (lead p u z) (err p u z) :=
  transfer_estimate D hr.nonneg hr.prob hr.interaction.le hr.occupied.le hr.lower hr.budget

end Spin

#print axioms Spin.small_formula
#print axioms Spin.bond_pos
#print axioms Spin.radius_one
#print axioms Spin.radius_linear
#print axioms Spin.large_field
#print axioms Spin.high_field_region
#print axioms Spin.weak
#print axioms Spin.cut_pos
#print axioms Spin.weak_region
#print axioms Spin.slab_perturbation
