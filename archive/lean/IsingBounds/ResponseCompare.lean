import IsingBounds.ResponseKernel

/-!
# Comparison with the response at a positive field

For n ≥ 2 consider the field with tanh h = 1/n. The pointwise comparison
holds even at zero angle, without an assumption on the spectrum.
-/
noncomputable section
open Finset
namespace IsingBounds.Response

theorem scaled_le_one (θ : ℝ) {n : ℕ} (hn : 0 < n) : v θ * J θ n ≤ 1 := by
  rw [identity θ hn]
  exact sub_le_self _ (div_nonneg (fejerD_nonneg _ _) (sq_nonneg _))

private theorem lower_fejer (θ : ℝ) {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    (k:ℝ)^2 * (1 - (n:ℝ)^2*v θ/3) ≤ fejerD θ k := by
  have hkn' : (k:ℝ)^2 ≤ (n:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left hkn 2
  have hj : J θ k ≤ (n:ℝ)^2 / 3 := by linarith [J_le θ hk]
  have h : 1 - v θ * J θ k = fejerD θ k / (k:ℝ)^2 := by linarith [identity θ hk]
  rw [eq_div_iff (by positivity)] at h
  rw [← h, mul_comm (1 - _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hj (v_nonneg θ)]

private theorem lower_J (θ : ℝ) {n : ℕ} (hn : 0 < n) :
    ((n:ℝ)^2-1)/3 * (1 - (n:ℝ)^2*v θ/3) ≤ J θ n := by
  calc
    _ = 4/(n:ℝ)^2 * ((∑ j ∈ range (n-1), ((n:ℝ)-(j+1))*((j:ℝ)+1)^2) *
        (1 - (n:ℝ)^2*v θ/3)) := by rw [quadratic_sum]; field_simp; ring
    _ ≤ _ := by
      rw [sum_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro j hj
      have := mem_range.mp hj
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr
        (show (j:ℝ)+1 ≤ n by exact_mod_cast (show j+1 ≤ n by omega)))
      simpa only [Nat.cast_add, Nat.cast_one] using
        lower_fejer θ (k := j+1) (n := n) (by omega) (by omega)

/-- The two regimes meet at n²v = 4/3. -/
theorem lower (θ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (n:ℝ)^2/4 ≤ J θ n * (1 + ((n:ℝ)^2-1)*v θ) := by
  have hn' : 0 < n := by omega
  have hn2 : 4 ≤ (n:ℝ)^2 := by
    have h : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    nlinarith
  have hv := v_nonneg θ
  let z := (n:ℝ)^2 * v θ
  rcases le_total (4/3) z with h|h
  · have hp : 0 < v θ := by
      by_contra! hz
      dsimp [z] at h
      linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (n:ℝ)) hz]
    have hA : fejerD θ n ≤ 3/4*(n:ℝ)^2 := by
      apply le_of_mul_le_mul_left _ hp
      dsimp [z] at h
      linarith [fejerD_v θ n, Real.neg_one_le_cos ((n:ℝ)*θ)]
    have hj : 1/4 ≤ v θ*J θ n := by
      rw [identity θ hn']
      linarith [(div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)).mpr hA]
    linarith [mul_le_mul_of_nonneg_left hj (sq_nonneg (n:ℝ)),
      mul_nonneg (sub_nonneg.mpr (v_le_one θ)) (J_nonneg θ n)]
  · have hz : 0 ≤ z := by unfold z; positivity
    have h1 : 0 ≤ 1-z/3 := by linarith
    have h2 : 1+3*z/4 ≤ 1+((n:ℝ)^2-1)*v θ := by
      dsimp [z]
      linarith [mul_le_mul_of_nonneg_right hn2 hv]
    have h3 : (1-z/3)*(1+3*z/4) ≥ 1 := by nlinarith
    calc
      _ ≤ (n:ℝ)^2/4 * ((1-z/3)*(1+3*z/4)) :=
        le_mul_of_one_le_right (by positivity) h3
      _ = (n:ℝ)^2/4 * (1-z/3) * (1+3*z/4) := by ring
      _ ≤ _ := mul_le_mul
        ((mul_le_mul_of_nonneg_right (by linarith : (n:ℝ)^2/4 ≤ (n^2-1)/3) h1).trans
          (lower_J θ hn')) h2 (by positivity) (J_nonneg θ n)

theorem upper (θ : ℝ) {n : ℕ} (hn : 0 < n) :
    J θ n * (1 + ((n:ℝ)^2-1)*v θ) ≤ 4*(n:ℝ)^2/3 := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn2 : 0 ≤ (n:ℝ)^2-1 := by nlinarith
  linarith [J_le θ hn, mul_le_mul_of_nonneg_left (scaled_le_one θ hn) hn2]

theorem den_pos (θ : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    0 < 1 - 2*t*Real.cos θ + t^2 := by
  linarith [sq_pos_of_pos (sub_pos.mpr ht.2),
    mul_nonneg ht.1.le (sub_nonneg.mpr (Real.cos_le_one θ))]

theorem at_scale {n : ℕ} (hn : 2 ≤ n) : ((n:ℝ)-1)/(n+1) ∈ Set.Ioo (0:ℝ) 1 := by
  have h : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  exact ⟨div_pos (by linarith) (by positivity),
    (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem poisson_scale (θ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    poisson (((n:ℝ)-1)/(n+1)) θ * (1 + ((n:ℝ)^2-1)*v θ) = n := by
  unfold poisson v
  rw [div_mul_eq_mul_div, div_eq_iff (den_pos θ (at_scale hn)).ne']
  field_simp
  ring

theorem bounds (θ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (n:ℝ)/4 * poisson ((n-1)/(n+1)) θ ≤ J θ n ∧
    J θ n ≤ 4*(n:ℝ)/3 * poisson ((n-1)/(n+1)) θ := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h : 0 < 1 + ((n:ℝ)^2-1)*v θ := by
    have := mul_nonneg (show 0 ≤ (n:ℝ)^2-1 by nlinarith) (v_nonneg θ)
    linarith
  constructor <;> apply le_of_mul_le_mul_right _ h
  · rw [mul_assoc, poisson_scale θ hn]
    linarith [lower θ hn]
  · rw [mul_assoc (4*(n:ℝ)/3), poisson_scale θ hn]
    linarith [upper θ (show 0 < n by omega)]

end IsingBounds.Response
