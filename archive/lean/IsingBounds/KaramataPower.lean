import IsingBounds.KaramataCut

/-!
# Karamata's power-series theorem for a pure power

Input: nonnegative coefficients with a finite Laplace transform at positive
arguments. A power asymptotic at zero determines the exact leading term of
the partial sums, including its Gamma factor.
-/
noncomputable section
open Filter Topology Real Finset
namespace IsingBounds.Karamata
open Taub

def laplace (a : ℕ → ℝ) (x : ℝ) : ℝ := ∑' j, a j * exp (-x) ^ j

def tilt (a : ℕ → ℝ) (ρ A : ℝ) (n j : ℕ) : ℝ :=
  Gamma ρ / A * (a j * z n ^ j / (n:ℝ)^ρ)

theorem tilt_row (a : ℕ → ℝ) {ρ A : ℝ} (n k : ℕ) (hn : 0 < n) :
    let t := ((k:ℝ)+1) / n
    row (tilt a ρ A) n (fun x => x^k) =
      Gamma ρ / A * ((1/((k:ℝ)+1))^ρ * (t^ρ * laplace a t)) := by
  dsimp only
  have hn' : 0 < (n:ℝ) := by positivity
  have he : exp (-(((k:ℝ)+1) / n)) = z n ^ (k+1) := by
    rw [z_pow, Nat.cast_add, Nat.cast_one, neg_div]
  rw [laplace, he, ← mul_assoc ((1/((k:ℝ)+1))^ρ), ← Real.mul_rpow (by positivity) (by positivity),
    show 1 / ((k:ℝ)+1) * (((k:ℝ)+1)/n) = 1/(n:ℝ) by field_simp,
    Real.div_rpow zero_le_one hn'.le, Real.one_rpow, row, ← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro j
  dsimp only [tilt]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm (k+1), Nat.mul_add, pow_add, Nat.mul_one]
  ring

theorem tilt_sum (a : ℕ → ℝ) (ρ A : ℝ) (n : ℕ) :
    partialRow (tilt a ρ A) n = Gamma ρ / A * ((∑ j ∈ range n, a j) / (n:ℝ)^ρ) := by
  rw [partialRow, Finset.sum_div, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  have h := (pow_pos (z_pos n) j).ne'
  rw [tilt, mul_div_assoc, div_right_comm, mul_div_cancel_right₀ _ h]

theorem sample_limit {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => s/(n:ℝ)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_natCast_atTop_atTop.const_div_atTop s, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_pos hs (by positivity)

theorem power_series {a : ℕ → ℝ} {ρ A : ℝ} (hρ : 0 < ρ) (hA : 0 < A)
    (ha : ∀ j, 0 ≤ a j)
    (hs : ∀ x : ℝ, 0 < x → Summable (fun j => a j * exp (-x)^j))
    (hm : Tendsto (fun x : ℝ => x^ρ * laplace a x) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun n : ℕ => (∑ j ∈ range n, a j) / (n:ℝ)^ρ) atTop
      (𝓝 (A / Gamma (ρ+1))) := by
  have hg := Gamma_pos_of_pos hρ
  have hh : Moments (tilt a ρ A) ρ := by
    refine ⟨hρ, ?_, ?_, ?_⟩
    · intro n j
      exact mul_nonneg (div_nonneg hg.le hA.le)
        (div_nonneg (mul_nonneg (ha _) (pow_nonneg (z_pos n).le _))
          (rpow_nonneg (by positivity) _))
    · intro n hn
      exact ((hs ((n:ℝ)⁻¹) (by positivity)).div_const _).mul_left _
    · intro k
      have hh := ((hm.comp (sample_limit (show 0 < (k:ℝ)+1 by positivity))).const_mul
        ((1/((k:ℝ)+1))^ρ)).const_mul (Gamma ρ / A)
      rw [show Gamma ρ / A * ((1 / ((k:ℝ)+1))^ρ * A) =
        (1 / ((k:ℝ)+1))^ρ * Gamma ρ by field_simp] at hh
      apply hh.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact (tilt_row a n k hn).symm
  have ht := hh.cumulative.const_mul (A / Gamma ρ)
  rw [Gamma_add_one hρ.ne', show A / Gamma ρ * (1/ρ) = A/(ρ*Gamma ρ) by ring] at *
  apply ht.congr'
  filter_upwards with n
  rw [tilt_sum, ← mul_assoc, div_mul_div_cancel₀ hg.ne', div_self hA.ne', one_mul]

end IsingBounds.Karamata
