import IsingBounds.Acceleration
import IsingBounds.Karamata

/-! The power law, where used, is an explicit premise on the right branch. -/
noncomputable section
open Filter Topology Set
namespace IsingBounds.Torus

def estimate (K : ℝ) (n : ℕ) := raw K n - predict (moments K) n

theorem field_bounds (K : ℝ) (hK : 0 ≤ K) {n : ℕ} (hn : 2 ≤ n) :
    let m := deriv (bulk K) (Scale.scale n)
    m / (128*(n:ℝ)) ≤ error K n ∧ error K n ≤ 2*m / n := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh := lt_of_lt_of_le (by positivity) (Scale.order_field_bounds hn').1
  dsimp only
  rw [mag_eq K hK hh, error, raw, add_comm (3*K), ← sub_sub_eq_add_sub]
  exact (cubes_cubicFamily K hK).stable.tail_field_bounds (zero_series_limit K hK) hn

theorem scaling (K : ℝ) (hK : 0 ≤ K) {a A : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hA : 0 < A)
    (hm : Tendsto (fun h : ℝ => deriv (bulk K) h / h^a) (𝓝[>] 0) (𝓝 A)) :
    let ρ := 2-a
    let B := A / (2:ℝ)^a / Real.Gamma (3-a)
    (Tendsto (indexEstimate (moments K)) atTop (𝓝 ρ)) ∧
    (Tendsto (fun n : ℕ => X (moments K) n / (n:ℝ)^(ρ-1)) atTop (𝓝 (4*B/(ρ+1)))) ∧
    (Tendsto (fun n : ℕ => (n:ℝ)^(1+a) * error K n) atTop (𝓝 (B*ρ/(3-ρ)))) ∧
    (Tendsto (fun n : ℕ => (n:ℝ)^2 * error K n / X (moments K) n)
      atTop (𝓝 (amplitude ρ))) ∧
    (Tendsto (fun n : ℕ => (estimate K n - bulk K 0) / error K n) atTop (𝓝 0)) := by
  have hr : 2-a ∈ Icc (1:ℝ) 2 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hb := div_pos (div_pos hA (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) a))
    (Real.Gamma_pos_of_pos (show 0 < 3-a by linarith [ha.2]))
  have hs := karamata K hK (by linarith [ha.2]) hA hm
  have hp := zero_series_limit K hK
  have e (n) : error K n = fillTail (moments K) 0 (n-1) 1 - (bulk K 0 - 3*K) := by
    unfold error raw
    ring
  refine ⟨index_limit hr hb hs, X_power hr.1 hs, ?_, ?_, ?_⟩
  · apply (tail_power (by linarith [ha.1] : 2-a < 3) hs hp).congr'
    filter_upwards with n
    rw [e, show 3-(2-a) = 1+a by ring]
  · simp_rw [e]
    exact amplitude_ratio hr hb hs hp
  · apply (adaptive_relative hr hb hs hp).congr'
    filter_upwards with n
    rw [e, estimate, adaptive, raw]
    congr 1
    ring

end IsingBounds.Torus
