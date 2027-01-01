import IsingBounds.PowerX
import IsingBounds.PowerTail
import IsingBounds.Uniform

/-! # Estimating both the scaling index and the missing pressure
The multiplier is calibrated to the two profiles D_j=const and D_j=j.
The clipping prevents a spurious division by a small number at low orders.
-/
noncomputable section
open Filter Topology Set
namespace IsingBounds

def indexEstimate (G : ℕ → ℝ) (n : ℕ) : ℝ :=
  max 1 (min 2 ((1 - 1/(n:ℝ)) * (4 * HighTemp.S G n / ((n:ℝ)*X G n)) - 1))

def amplitude (d : ℝ) := d*(d+1)/(4*(3-d))

def factor (d : ℝ) (n : ℕ) :=
  amplitude d * (1 - (d-1)/(2*((n:ℝ)+1))) / (1 - (1/(n:ℝ))^2)

def predict (G : ℕ → ℝ) (n : ℕ) :=
  factor (indexEstimate G n) n * X G n / (n:ℝ)^2

def adaptive (G : ℕ → ℝ) (n : ℕ) := fillTail G 0 (n-1) 1 - predict G n

theorem calibrated_constant {n : ℕ} (hn : 2 ≤ n) (d : ℝ) :
    factor 1 n * (2*d*((n:ℝ)-1)/n) / (n:ℝ)^2 = d/(2*n*(n+1)) := by
  have h : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h' : (0:ℝ) < n := by linarith
  have hn2 : (n:ℝ)^2 - 1 ≠ 0 := by nlinarith
  unfold factor amplitude
  field_simp
  ring

theorem calibrated_linear {n : ℕ} (hn : 2 ≤ n) (d : ℝ) :
    factor 2 n * (2*d*((n:ℝ)^2-1)/(3*n)) / (n:ℝ)^2 =
      d*(2*n+1)/(2*n*(n+1)) := by
  have h : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h' : (0:ℝ) < n := by linarith
  have hn2 : (n:ℝ)^2 - 1 ≠ 0 := by nlinarith
  unfold factor amplitude
  field_simp
  ring

variable {G : ℕ → ℝ} {ρ B : ℝ} (hr : ρ ∈ Icc (1:ℝ) 2) (hb : 0 < B)
    (hs : Tendsto (fun n : ℕ => HighTemp.S G n / (n:ℝ)^ρ) atTop (𝓝 B))
include hr hb hs

theorem index_limit : Tendsto (indexEstimate G) atTop (𝓝 ρ) := by
  have h := ((tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)).const_sub 1).mul
    (X_ratio hr.1 hb hs)
  have k := (tendsto_const_nhds (x:=(1:ℝ))).max
    ((tendsto_const_nhds (x:=(2:ℝ))).min (h.sub_const 1))
  rw [sub_zero, one_mul, add_sub_cancel_right, min_eq_right hr.2, max_eq_right hr.1] at k
  exact k

theorem factor_limit :
    Tendsto (fun n => factor (indexEstimate G n) n) atTop (𝓝 (amplitude ρ)) := by
  have h := index_limit hr hb hs
  have ha : Tendsto (fun n => amplitude (indexEstimate G n)) atTop (𝓝 (amplitude ρ)) :=
    (h.mul (h.add_const 1)).div ((h.const_sub 3).const_mul 4) (by linarith [hr.2])
  have hu := ((tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop).const_mul_atTop
    (show (0:ℝ) < 2 by norm_num))
  have hv := ((h.sub_const 1).div_atTop hu).const_sub 1
  have hw := ((tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)).pow 2).const_sub 1
  have k := (ha.mul hv).div hw (by norm_num)
  simp only [zero_pow (by decide : 2 ≠ 0), sub_zero, div_one, mul_one] at k
  exact k

theorem predict_limit :
    Tendsto (fun n : ℕ => (n:ℝ)^(3-ρ) * predict G n) atTop (𝓝 (B*ρ/(3-ρ))) := by
  have h := (factor_limit hr hb hs).mul (X_power hr.1 hs)
  have ha : amplitude ρ * (4*B/(ρ+1)) = B*ρ/(3-ρ) := by
    have : 0 < ρ+1 := by linarith [hr.1]
    unfold amplitude
    field_simp
  rw [ha] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hpos : (0:ℝ) < n := by positivity
  rw [predict, show 3-ρ = 2-(ρ-1) by ring, Real.rpow_sub hpos 2 (ρ-1),
    Real.rpow_two]
  field_simp

end IsingBounds
