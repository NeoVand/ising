import IsingBounds.Response

/-! A direct comparison of n-2 cosine moments with n²-1 power moments. -/
noncomputable section
open Finset
namespace IsingBounds.Response

def powers (x : ℝ) (N : ℕ) := ∑ j ∈ range N, x^j

/-- Compare the truncated resolvent with a regularized resolvent at scale 1/N. -/
theorem power_bounds {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) {N : ℕ} (hp : 0 < N) :
    (N:ℝ) ≤ powers x N * (1+((N:ℝ)-1)*(1-x)) ∧
    powers x N * (1+((N:ℝ)-1)*(1-x)) ≤ 2*N := by
  have h : powers x N * (1-x) = 1-x^N := geom_sum_mul_neg _ _
  rw [mul_add, mul_one, mul_left_comm, h]
  have he : 0 ≤ x := hx.1
  have hg : 0 ≤ (N:ℝ)-1 := by exact sub_nonneg.mpr (by exact_mod_cast hp)
  constructor
  · have ha : 1 + ((N:ℝ)-1)*x^N ≤ powers x N := by
      cases N with
      | zero => omega
      | succ k =>
        rw [powers, sum_range_succ', pow_zero, add_comm _ (1:ℝ)]
        simp only [Nat.cast_succ, add_sub_cancel_right]
        apply add_le_add_right
        calc
          _ = ∑ _ ∈ range k, x^(k+1) := by simp
          _ ≤ _ := sum_le_sum (fun j hj =>
            pow_le_pow_of_le_one hx.1 hx.2 (by have := mem_range.mp hj; omega))
    linarith
  · have ha : powers x N ≤ N := by
      simpa [powers] using sum_le_card_nsmul (range N) (fun j => x^j) 1
        (fun j _ => pow_le_one₀ hx.1 hx.2)
    nlinarith [mul_nonneg hg (pow_nonneg he N)]

/-- Pointwise comparison, including the endpoint θ=0. -/
theorem quadratic (θ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    powers (1-v θ) (n^2) / 8 ≤ J θ n ∧ J θ n ≤ 4/3 * powers (1-v θ) (n^2) := by
  have hn' : 0 < n := by omega
  have hsq : 1 ≤ (n:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hn')
  have hp : 0 < 1 + ((n:ℝ)^2-1)*v θ :=
    add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr hsq) (v_nonneg _))
  have h := power_bounds (N:=n^2) (x:=1-v θ)
    ⟨sub_nonneg.mpr (v_le_one _), sub_le_self _ (v_nonneg _)⟩ (by positivity)
  rw [sub_sub_cancel, Nat.cast_pow] at h
  constructor <;> apply le_of_mul_le_mul_right _ hp
  · linarith [lower θ hn]
  · linarith [upper θ hn']

theorem quadratic_finite {ι : Type} [Fintype ι] (w θ : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) {n : ℕ} (hn : 2 ≤ n) :
    let Y := ∑ j ∈ range (n^2), ∑ i, w i * (1-v (θ i))^j
    Y / 8 ≤ X (moment w θ) n ∧ X (moment w θ) n ≤ 4/3 * Y := by
  dsimp only
  rw [sum_comm, X_moment w θ hs, Finset.sum_div, Finset.mul_sum]
  constructor <;> apply sum_le_sum <;> intro i _
  · rw [← mul_sum, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (quadratic (θ i) hn).1 (hw i)
  · rw [← mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (quadratic (θ i) hn).2 (hw i)

end IsingBounds.Response
