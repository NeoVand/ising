import IsingBounds.TauberianLocal
import IsingBounds.FejerContinuity

/-!
# Abel to Fejér at the positive real boundary

A sequential formulation allows the spectrum to change along the sequence.
No density for the zero distribution is assumed.
-/
noncomputable section
open Filter Topology
namespace IsingBounds
namespace Taub

private theorem sqrt_difference (a : ℕ → ℝ)
    (h : ∀ j k, |Real.sqrt (a (j+k)) - Real.sqrt (a j)| ≤ Real.sqrt (2*(k:ℝ)))
    (j n : ℕ) :
    |Real.sqrt (a j) - Real.sqrt (a n)| ≤ Real.sqrt (2*|(j:ℝ) - n|) := by
  rcases le_total n j with hnj|hjn
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hnj : (n:ℝ) ≤ j)), ← Nat.cast_sub hnj]
    simpa only [Nat.add_sub_of_le hnj] using h n (j-n)
  · rw [abs_sub_comm (Real.sqrt _), abs_sub_comm (j:ℝ),
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hjn : (j:ℝ) ≤ n)), ← Nat.cast_sub hjn]
    simpa only [Nat.add_sub_of_le hjn] using h j (n-j)

private theorem row_difference (a : ℕ → ℝ) (bd : ∀ j, 0 ≤ a j ∧ a j ≤ 2*j)
    (h : ∀ j k, |Real.sqrt (a (j+k)) - Real.sqrt (a j)| ≤ Real.sqrt (2*(k:ℝ)))
    (j n : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hu'' : |(j:ℝ) - n| = u*n) :
    |a j - a n| ≤ 4 * Real.sqrt (2*u) * n := by
  have hdiff := sqrt_difference a h j n
  rw [hu'', ← mul_assoc, Real.sqrt_mul (by positivity)] at hdiff
  have hj : (j:ℝ) ≤ 2*n := by
    have h0 := (le_abs_self ((j:ℝ)-n)).trans_eq hu''
    nlinarith
  have hjs : Real.sqrt (a j) ≤ 2*Real.sqrt n := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact ⟨by positivity, by linarith [(bd j).2]⟩
  have hns : Real.sqrt (a n) ≤ 2*Real.sqrt n := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact ⟨by positivity, by linarith [(bd n).2]⟩
  calc
    _ = |Real.sqrt (a j) - Real.sqrt (a n)| * (Real.sqrt (a j) + Real.sqrt (a n)) := by
      rw [← abs_of_nonneg (show 0 ≤ Real.sqrt (a j) + Real.sqrt (a n) by positivity),
        ← abs_mul, mul_comm (_ - _) (_ + _), ← sq_sub_sq, Real.sq_sqrt (bd j).1, Real.sq_sqrt (bd n).1]
    _ ≤ (Real.sqrt (2*u) * Real.sqrt n) * (4 * Real.sqrt n) := by
      exact mul_le_mul hdiff (by linarith) (by positivity) (by positivity)
    _ = _ := by
      linear_combination 4 * Real.sqrt (2*u) * Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)

private theorem local_error (a : ℕ → ℕ → ℝ) (m : ℕ → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hm : ∀ n, |m n| ≤ C)
    (bd : ∀ n j, 0 ≤ a n j ∧ a n j ≤ 2*j)
    (h : ∀ n j k, |Real.sqrt (a n (j+k)) - Real.sqrt (a n j)| ≤ Real.sqrt (2*(k:ℝ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 0 < n → ∀ j : ℕ, |z n ^ j - Real.exp (-1)| < δ →
      |(a n j - m n*j) - (a n n - m n*n)| ≤ ε*n := by
  let u (x : ℝ) := |Real.log x + 1|
  let F (x : ℝ) := 4*Real.sqrt (2*u x) + (C+1)*u x
  have h0 : ContinuousAt F (Real.exp (-1)) := by
    unfold F u
    fun_prop (disch := exact (Real.exp_pos _).ne')
  obtain ⟨δ,hδ,hf⟩ := Metric.continuousAt_iff.mp h0 (min ε 1) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro n hn j hj
  have hn' : (0:ℝ) < n := by positivity
  let x := z n ^ j
  have hx : F x < min ε 1 := by
    have hx' := hf (x := x) (by rwa [Real.dist_eq])
    rw [Real.dist_eq, show F (Real.exp (-1)) = 0 by simp [F,u], sub_zero] at hx'
    exact (le_abs_self _).trans_lt hx'
  have hp : 0 ≤ u x := abs_nonneg _
  have hl : |(j:ℝ) - n| = u x*n := by
    unfold u x
    rw [z_pow, Real.log_exp, ← abs_of_nonneg hn'.le, ← abs_mul]
    have hh : (-(j:ℝ)/n + 1)*n = -((j:ℝ)-n) := by field_simp; ring
    rw [abs_of_nonneg hn'.le, hh, abs_neg]
  have hs : u x ≤ 1 := by
    have hh := (lt_min_iff.mp hx).2
    unfold F at hh
    nlinarith [Real.sqrt_nonneg (2*u x)]
  have hr := row_difference (a n) (bd n) (h n) j n hp hs hl
  calc
    _ = |(a n j-a n n)-m n*((j:ℝ)-n)| := by congr 1; ring
    _ ≤ |a n j-a n n| + |m n*((j:ℝ)-n)| := abs_sub _ _
    _ ≤ 4*Real.sqrt (2*u x)*n + C * (u x*n) := by
      rw [abs_mul, hl]
      exact add_le_add hr (mul_le_mul_of_nonneg_right (hm n) (by positivity))
    _ = (4*Real.sqrt (2*u x) + C * u x)*n := by ring
    _ ≤ ε*n := by
      apply mul_le_mul_of_nonneg_right _ hn'.le
      have hh := (lt_min_iff.mp hx).1
      unfold F at hh
      linarith

private theorem abel_shift (a : ℕ → ℝ) (bd : ∀ j, 0 ≤ a j ∧ a j ≤ 2*j)
    (m : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    abel (fun j => a j - m*j) t =
      t * ((1-t)^2 * (∑' j : ℕ, a (j+1) * t^j) - m) := by
  have h := first_moment ht ht1
  have sm : Summable (fun j : ℕ => a j * t^j) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (bd j).1 (pow_nonneg ht _))
      (fun j => ?_) (h.mul_left 2).summable
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (bd j).2 (pow_nonneg ht _)
  have a0 : a 0 = 0 := le_antisymm (by simpa using (bd 0).2) (bd 0).1
  have hs : (∑' j : ℕ, a j * t^j) = t * ∑' j : ℕ, a (j+1) * t^j := by
    rw [sm.tsum_eq_zero_add, a0, zero_mul, zero_add, ← tsum_mul_left]
    apply tsum_congr
    intro j
    rw [pow_succ]
    ring
  unfold abel
  simp only [sub_mul, mul_assoc m]
  rw [sm.tsum_sub (h.mul_left m).summable, (h.mul_left m).tsum_eq, hs]
  have a' := (sub_pos.mpr ht1).ne'
  field_simp

/-- Abel convergence along the integer rays, for a triangular array. The row
index is permitted to vary with n and the target sequence need only be bounded. -/
theorem array (a : ℕ → ℕ → ℝ) (m : ℕ → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hm : ∀ n, |m n| ≤ C)
    (bd : ∀ n j, 0 ≤ a n j ∧ a n j ≤ 2*j)
    (h : ∀ n j k, |Real.sqrt (a n (j+k)) - Real.sqrt (a n j)| ≤ Real.sqrt (2*(k:ℝ)))
    (hab : ∀ k : ℕ, Tendsto (fun n => (1-z n^(k+1))^2 *
      (∑' j : ℕ, a n (j+1) * (z n^(k+1))^j) - m n) atTop (𝓝 0)) :
    Tendsto (fun n => a n n / (n:ℝ) - m n) atTop (𝓝 0) := by
  let b (n j : ℕ) := a n j - m n*j
  have hb (n j : ℕ) : |b n j| ≤ (2+C)*j := by
    unfold b
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (bd n j).1, abs_mul, abs_of_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j), add_mul]
    exact add_le_add (bd n j).2 (mul_le_mul_of_nonneg_right (hm n) (by positivity))
  have hh (k : ℕ) : Tendsto (fun n => abel (b n) (z n^(k+1))) atTop (𝓝 0) := by
    have hz := (z_tendsto.pow (k+1)).mul (hab k)
    rw [mul_zero] at hz
    apply hz.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (abel_shift (a n) (bd n) (m n) (pow_nonneg (z_pos n).le _)
      (pow_lt_one₀ (z_pos n).le (z_lt hn) (by omega))).symm
  apply (diagonal (by positivity) hb hh (local_error a m hc hm bd h)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold b
  rw [sub_div, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

end Taub

/-- The positive real Abel limit of the magnetization determines its Fejér
means. Only the spectral bounds and the square-root modulus are required. -/
theorem abel_to_fejer (G : ℕ → ℝ) (m : ℝ)
    (bd : ∀ j, 0 ≤ D G j ∧ D G j ≤ 2*j)
    (h : ∀ j k, |Real.sqrt (D G (j+k)) - Real.sqrt (D G j)| ≤ Real.sqrt (2*(k:ℝ)))
    (hab : Tendsto (fun t : ℝ => (1-t)^2 * ∑' j : ℕ, D G (j+1) * t^j)
      (𝓝[<] 1) (𝓝 m)) :
    Tendsto (fun n : ℕ => D G n / n) atTop (𝓝 m) := by
  have hz (k : ℕ) : Tendsto (fun n => Taub.z n^(k+1)) atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using Taub.z_tendsto.pow (k+1), ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact pow_lt_one₀ (Taub.z_pos n).le (Taub.z_lt hn) (by omega)
  have H := Taub.array (fun _ => D G) (fun _ => m) (abs_nonneg m)
    (fun _ => le_rfl) (fun _ => bd) (fun _ => h) (fun k => by
      simpa only [sub_self, Function.comp_def] using (hab.comp (hz k)).sub_const m)
  simpa only [sub_add_cancel, zero_add] using H.add_const m


/-- The same implication is uniform over an arbitrary family. In the Ising
application, uniform Abel convergence is the separate physical input. -/
theorem abel_to_fejer_uniform {α : Type*} (G : α → ℕ → ℝ) (m : α → ℝ)
    {C : ℝ} (hc : 0 ≤ C) (hm : ∀ x, |m x| ≤ C)
    (bd : ∀ x j, 0 ≤ D (G x) j ∧ D (G x) j ≤ 2*j)
    (h : ∀ x j k, |Real.sqrt (D (G x) (j+k)) - Real.sqrt (D (G x) j)| ≤ Real.sqrt (2*(k:ℝ)))
    (hab : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[<] 1, ∀ x,
      |(1-t)^2 * (∑' j : ℕ, D (G x) (j+1) * t^j) - m x| < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x, |D (G x) n / n - m x| < ε := by
  classical
  intro ε hε
  rcases isEmpty_or_nonempty α with hα|hα
  · exact Eventually.of_forall fun _ x => isEmptyElim x
  let x₀ := Classical.choice hα
  let bad (n : ℕ) (x : α) := ε ≤ |D (G x) n / n - m x|
  let u (n : ℕ) := if h : ∃ x, bad n x then Classical.choose h else x₀
  have hz (k : ℕ) : Tendsto (fun n => Taub.z n^(k+1)) atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using Taub.z_tendsto.pow (k+1), ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact pow_lt_one₀ (Taub.z_pos n).le (Taub.z_lt hn) (by omega)
  have H := Taub.array (fun n => D (G (u n))) (fun n => m (u n)) hc
    (fun n => hm (u n)) (fun n => bd (u n)) (fun n => h (u n)) (fun k => by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      filter_upwards [(hz k).eventually (hab δ hδ)] with n hn
      rw [Real.dist_eq, sub_zero]
      exact hn (u n))
  filter_upwards [Metric.tendsto_nhds.mp H ε hε] with n hn
  rw [Real.dist_eq, sub_zero] at hn
  intro x
  by_contra! he
  have he' : ∃ y, bad n y := ⟨x, he⟩
  have hu : bad n (u n) := by
    rw [show u n = Classical.choose he' by simp [u, he']]
    exact Classical.choose_spec he'
  exact hn.not_ge hu

end IsingBounds
