import IsingBounds.TailLower
import IsingBounds.TailUpper
import IsingBounds.Phase

/-!
# Transfer of power bounds from magnetization to the pressure tail

For each order n the only field estimate needed is at h = arctanh(1/n).
The constants do not depend on the family, the order, or the exponent in
[0,1]. In particular no limit of M(h)/h^a is assumed. The critical and
square-lattice examples explicitly assume the relevant field estimates.
-/
noncomputable section
open Filter Topology
namespace IsingBounds
namespace Scale

/-- Uniform comparison for the field sampled at every order. -/
theorem order_field_bounds {n : ℝ} (hn : 2 ≤ n) :
    1/n ≤ scale n ∧ scale n ≤ (4/3)/n := by
  have hn' : 0 < n := by linarith
  have ht : 0 < 1/n := by positivity
  have ht' : 1/n < 1 := (div_lt_one hn').mpr (by linarith)
  have ht'' : 1/n ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hn
  have hlog : 1/2 * Real.log ((1 + 1/n)/(1 - 1/n)) = scale n := by
    have h₁ : 0 < n-1 := by linarith
    rw [scale, show (1 + 1/n)/(1 - 1/n) = (n+1)/(n-1) by field_simp]
    ring
  have hl := Real.sum_range_le_log_div ht.le ht' 1
  have hu := Real.log_div_le_sum_range_add ht.le ht' 0
  rw [hlog] at hl hu
  constructor
  · simpa using hl
  · have hu' : scale n ≤ (1/n)/(1-(1/n)^2) := by simpa using hu
    have hb : 3/4 ≤ 1-(1/n)^2 := by
      nlinarith [pow_le_pow_left₀ ht.le ht'' 2]
    refine hu'.trans (le_trans (div_le_div_of_nonneg_left ht.le (by norm_num) hb) ?_)
    exact le_of_eq (by ring)

/-- Constants uniform over exponents from zero to one, including the endpoints. -/
theorem order_field_power {n a : ℝ} (hn : 2 ≤ n) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    1/n^a ≤ (scale n)^a ∧ (scale n)^a ≤ (4/3)/n^a := by
  have hp : 0 < n := by linarith
  have hb := order_field_bounds hn
  have hs : 0 < scale n := lt_of_lt_of_le (by positivity) hb.1
  constructor
  · have hl := Real.rpow_le_rpow (by positivity) hb.1 ha.1
    rwa [Real.div_rpow (by norm_num) hp.le, Real.one_rpow] at hl
  · have hu := Real.rpow_le_rpow hs.le hb.2 ha.1
    rw [Real.div_rpow (by norm_num) hp.le] at hu
    refine hu.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4/3) ha.2

end Scale
namespace Stable
open Scale
variable {b : ℕ → Box} {G : ℕ → ℝ} (s : Stable b G)
include s

theorem X_field_bounds {n : ℕ} (hn : 2 ≤ n) :
    (n:ℝ)/4 * fieldMag G (scale n) ≤ X G n ∧
    X G n ≤ 4*(n:ℝ)/3 * fieldMag G (scale n) := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [fieldMag, scale_fugacity (by linarith)]
  exact s.X_bounds hn

variable {p : ℝ} (hp : Tendsto (fun m => seriesPartial G m 1) atTop (𝓝 p))
include hp

/-- Direct finite error bounds as functions of a single positive-field value. -/
theorem tail_field_bounds {n : ℕ} (hn : 2 ≤ n) :
    fieldMag G (scale n) / (128 * n) ≤ fillTail G 0 (n-1) 1 - p ∧
    fillTail G 0 (n-1) 1 - p ≤ 2 * fieldMag G (scale n) / n := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  constructor
  · refine le_trans ?_ (s.tail_lower hp hn)
    refine le_trans ?_ (div_le_div_of_nonneg_right (s.X_field_bounds hn).1 (by positivity))
    field_simp
    exact le_of_eq (by ring)
  · have hr : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hm := (s.magBounds (Response.at_scale hn)).1
    have ht := seriesTail_lt (n-1) hr
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel] at ht
    rw [fieldMag, scale_fugacity (by linarith), ← neg_sub]
    refine (neg_le_abs _).trans ((s.raw_response hn hr hp).trans ?_)
    exact (mul_le_mul_of_nonneg_left ht.le
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hm)).trans_eq (by ring)

/-- A one-sided lower bound needs no upper estimate or regularity assumption. -/
theorem power_lower_at {n : ℕ} (hn : 2 ≤ n) {a c : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hc : 0 ≤ c)
    (hm : c * (scale n)^a ≤ fieldMag G (scale n)) :
    c/4 * (n:ℝ)^(1-a) ≤ X G n ∧
    c/128 * (n:ℝ)^(-1-a) ≤ fillTail G 0 (n-1) 1 - p := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < n := by linarith
  have h := (mul_le_mul_of_nonneg_left (order_field_power hn' ha).1 hc).trans hm
  constructor
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (by positivity)).trans
      (s.X_field_bounds hn).1)
    rw [Real.rpow_sub hpos, Real.rpow_one]
    exact le_of_eq (by ring)
  · refine le_trans ?_ ((div_le_div_of_nonneg_right h (by positivity)).trans
      (s.tail_field_bounds hp hn).1)
    rw [Real.rpow_sub hpos, Real.rpow_neg_one]
    exact le_of_eq (by ring)

/-- A one-sided upper bound needs no lower estimate. -/
theorem power_upper_at {n : ℕ} (hn : 2 ≤ n) {a C : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hC : 0 ≤ C)
    (hm : fieldMag G (scale n) ≤ C * (scale n)^a) :
    X G n ≤ 16*C/9 * (n:ℝ)^(1-a) ∧
    fillTail G 0 (n-1) 1 - p ≤ 8*C/3 * (n:ℝ)^(-1-a) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < n := by linarith
  have h := hm.trans (mul_le_mul_of_nonneg_left (order_field_power hn' ha).2 hC)
  constructor
  · refine (s.X_field_bounds hn).2.trans ?_
    refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 4*n/3)).trans_eq ?_
    rw [Real.rpow_sub hpos, Real.rpow_one]
    ring
  · refine (s.tail_field_bounds hp hn).2.trans ?_
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num :
      (0:ℝ) ≤ 2)) hpos.le).trans_eq ?_
    rw [Real.rpow_sub hpos, Real.rpow_neg_one]
    ring

/-- Two-sided power bounds hold along every sufficiently large order. -/
theorem power_bounds {a c C : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hc : 0 < c) (hC : 0 < C)
    (hm : ∀ᶠ h in 𝓝[>] (0:ℝ), c*h^a ≤ fieldMag G h ∧ fieldMag G h ≤ C*h^a) :
    ∀ᶠ n : ℕ in atTop,
      X G n ∈ Set.Icc (c/4 * (n:ℝ)^(1-a)) (16*C/9 * (n:ℝ)^(1-a)) ∧
      fillTail G 0 (n-1) 1 - p ∈ Set.Icc (c/128 * (n:ℝ)^(-1-a)) (8*C/3 * (n:ℝ)^(-1-a)) := by
  filter_upwards [eventually_ge_atTop 2, scale_limit.eventually hm] with n hn h
  have hl := s.power_lower_at hp hn ha hc.le h.1
  have hu := s.power_upper_at hp hn ha hC.le h.2
  exact ⟨⟨hl.1, hu.1⟩, ⟨hl.2, hu.2⟩⟩

/-- The critical h^(1/3) lower bound implies a pressure tail of at least order n^(-4/3). -/
theorem critical_tail_lower {c : ℝ} (hc : 0 < c)
    (hm : ∀ᶠ h in 𝓝[>] (0:ℝ), c*h^((1:ℝ)/3) ≤ fieldMag G h) :
    ∀ᶠ n : ℕ in atTop, c/128 * (n:ℝ)^((-4:ℝ)/3) ≤ fillTail G 0 (n-1) 1 - p := by
  filter_upwards [eventually_ge_atTop 2, scale_limit.eventually hm] with n hn h
  rw [show (-4:ℝ)/3 = -1-1/3 by ring]
  exact (s.power_lower_at hp hn (a := 1/3) ⟨by norm_num, by norm_num⟩ hc.le h).2

/-- Square-lattice exponent example. Stabilization and the two critical field
estimates are hypotheses. The conclusions are independent of a limiting amplitude. -/
theorem square_lattice_power_bounds {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hm : ∀ᶠ h in 𝓝[>] (0:ℝ), c*h^((1:ℝ)/15) ≤ fieldMag G h ∧
      fieldMag G h ≤ C*h^((1:ℝ)/15)) :
    ∀ᶠ n : ℕ in atTop,
      X G n ∈ Set.Icc (c/4 * (n:ℝ)^((14:ℝ)/15)) (16*C/9 * (n:ℝ)^((14:ℝ)/15)) ∧
      fillTail G 0 (n-1) 1 - p ∈ Set.Icc (c/128 * (n:ℝ)^((-16:ℝ)/15))
        (8*C/3 * (n:ℝ)^((-16:ℝ)/15)) := by
  rw [show (14:ℝ)/15 = 1-1/15 by ring, show (-16:ℝ)/15 = -1-1/15 by ring]
  exact s.power_bounds hp (a := 1/15) ⟨by norm_num, by norm_num⟩ hc hC hm

end Stable
end IsingBounds
