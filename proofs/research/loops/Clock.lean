import Short

open Finset IsingBand Spin Real Filter
noncomputable section
namespace IsingShort

def ticks (k : ℕ) := ⌈(3 / log 2) * log (k:ℝ)⌉₊ + 3
theorem ticks_ge (k : ℕ) : 3 ≤ ticks k := Nat.le_add_left _ _

theorem ticks_upper :
    ∀ᶠ k : ℕ in atTop, (ticks k:ℝ) ≤ (7/log 2)*log (k:ℝ) := by
  filter_upwards [eventually_ge_atTop 2] with k hk
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hs := Real.log_le_log (by norm_num) h
  have h' : 0 ≤ 3/log 2 * log (k:ℝ) := mul_nonneg (by positivity) (by linarith)
  have hc := Nat.ceil_lt_add_one h'
  have hm : (3/log 2)*log (k:ℝ)+4 ≤ (7/log 2)*log (k:ℝ) := by
    field_simp
    linarith
  unfold ticks
  push_cast
  linarith

theorem ticks_power (k : ℕ) (hk : 0 < (k:ℝ)) :
    (1/2:ℝ)^(ticks k - 2) ≤ 1/(k:ℝ)^3 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hc : (3/log 2)*log (k:ℝ) ≤ ((ticks k-2:ℕ):ℝ) := by
    unfold ticks
    rw [Nat.add_sub_assoc (by decide : 2 ≤ 3)]
    push_cast
    linarith [Nat.le_ceil ((3/log 2) * log (k:ℝ))]
  have hb : (k:ℝ)^3 ≤ 2^(ticks k-2) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
    push_cast
    field_simp at hc
    linarith
  rw [div_pow,one_pow]
  exact one_div_le_one_div_of_le (by positivity) hb

theorem ticks_small {u : ℝ} (hu : 0 ≤ u) :
    ∀ᶠ k : ℕ in atTop,
      2*(k:ℝ)^2 * (4*u*(1/2:ℝ)^(ticks k - 2)) ≤ log 2 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (8*u/log 2))]
    with k h hk
  have hpos : 0 < (k:ℝ) := by exact_mod_cast h
  have h' : 8*u ≤ (k:ℝ)*log 2 := (div_le_iff₀ h2).mp hk
  calc
    _ ≤ 2*(k:ℝ)^2*(4*u*(1/(k:ℝ)^3)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ticks_power k hpos)
        (by positivity)) (by positivity)
    _ ≤ log 2 := by field_simp; linarith
end IsingShort
#print axioms IsingShort.ticks_ge
#print axioms IsingShort.ticks_upper
#print axioms IsingShort.ticks_power
#print axioms IsingShort.ticks_small

