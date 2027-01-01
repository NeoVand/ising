import IsingBounds.Karamata

/-!
# Removing the linear part of the Fejér squares

The change of coefficients is algebraic. It does not assume that the
normalized residual sequence is itself a ferromagnetic spectrum. Its
nonnegativity is a separate hypothesis of the Tauberian theorem below.
-/
noncomputable section
open Filter Topology Finset
namespace IsingBounds.Connected

/-- Only the positive-index coefficients are used by D and the pressure. -/
def residual (G : ℕ → ℝ) (m : ℝ) (j : ℕ) := G j / (1-m)

theorem residual_D (G : ℕ → ℝ) {m : ℝ} (hm : m < 1) (n : ℕ) :
    D (residual G m) n = (D G n - m*n)/(1-m) := by
  have h := sub_pos.mpr hm
  unfold D residual
  simp_rw [← mul_div_assoc, ← sum_div]
  field_simp
  ring

theorem residual_series (G : ℕ → ℝ) {m : ℝ} (hm : m < 1) (n : ℕ) :
    seriesPartial (residual G m) n 1 = seriesPartial G n 1 / (1-m) := by
  have h := sub_pos.mpr hm
  rw [seriesPartial, seriesPartial, sum_div]
  apply sum_congr rfl
  intro j _
  rw [residual_D G hm]
  push_cast
  field_simp
  ring

private theorem triangular (n : ℕ) :
    (∑ j ∈ range (n-1), ((n:ℝ)-(j+1))*((j:ℝ)+1)) = ((n:ℝ)^3 - n)/6 := by
  have h (k : ℕ) : D (fun j => (j:ℝ)) k = k + ((k:ℝ)^3-k)/3 := by
    induction k using Nat.twoStepInduction with
    | zero => simp [D]
    | one => simp [D]
    | more k ih ih' =>
      rw [D_recurrence, ih, ih']
      push_cast
      ring
  have e := h n
  simp only [D, Nat.cast_add, Nat.cast_one] at e
  linarith

theorem residual_X (G : ℕ → ℝ) {m : ℝ} (hm : m < 1) {n : ℕ} (hn : 0 < n) :
    X G n = (1-m)*X (residual G m) n + (2*m/3)*((n:ℝ)-1/n) := by
  have hp := sub_pos.mpr hm
  have e :
      (∑ j ∈ range (n-1), ((n:ℝ)-(j+1))*D G (j+1)) =
      (1-m)*(∑ j ∈ range (n-1), ((n:ℝ)-(j+1))*D (residual G m) (j+1)) +
        m*(∑ j ∈ range (n-1), ((n:ℝ)-(j+1))*((j:ℝ)+1)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [residual_D G hm, Nat.cast_succ]
    field_simp
    ring
  rw [triangular] at e
  rw [X, e, X]
  field_simp
  ring

theorem cancel_X (G : ℕ → ℝ) {m : ℝ} (hm : m < 1) {n : ℕ} (hn : 0 < n) :
    2*X G n - X G (2*n) =
    (1-m)*(2*X (residual G m) n - X (residual G m) (2*n)) - m/n := by
  rw [residual_X G hm hn, residual_X G hm (show 0 < 2*n by omega)]
  push_cast
  field_simp
  ring

private theorem linear_sum {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasSum (fun j : ℕ => ((j+1:ℕ):ℝ) * t^j) (1 / (1-t)^2) := by
  have h := (Taub.first_moment ht.1.le ht.2).add (hasSum_geometric_of_lt_one ht.1.le ht.2)
  have hp := sub_pos.mpr ht.2
  rw [show t/(1-t)^2 + (1-t)⁻¹ = 1/(1-t)^2 by field_simp; ring] at h
  simpa only [Nat.cast_succ, add_mul, one_mul] using h

variable {b : ℕ → Box} {G : ℕ → ℝ} (s : Stable b G)
include s

private theorem base_summable {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Summable (fun j => D G (j+1) * t^j) := by
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (s.bounds _).1 (pow_nonneg ht.1.le j))
    _ ((linear_sum ht).mul_left 2).summable
  intro j
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (s.bounds _).2 (pow_nonneg ht.1.le j)

theorem residual_sum {m t : ℝ} (hm : m < 1) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasSum (fun j => D (residual G m) (j+1) * t^j)
      (((∑' j, D G (j+1) * t^j) - m*(1/(1-t)^2))/(1-m)) := by
  have h := (((base_summable s ht).hasSum.sub ((linear_sum ht).mul_left m))).div_const (1-m)
  apply h.congr_fun
  intro j
  rw [residual_D G hm]
  ring

theorem residual_field {m h : ℝ} (hm : m < 1) (hh : 0 < h) :
    fieldMag (residual G m) h = (fieldMag G h - m)/(1-m) := by
  have hp := sub_pos.mpr (field_fugacity hh).2
  rw [fieldMag, fieldMag, bulkMag, bulkMag, (residual_sum s hm (field_fugacity hh)).tsum_eq]
  rw [← mul_div_assoc, mul_sub, mul_left_comm _ m, mul_div_cancel₀ _ (pow_ne_zero 2 hp.ne'),
    mul_one]

end IsingBounds.Connected
