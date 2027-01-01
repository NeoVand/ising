import IsingBounds.TauberianWeights

/-!
# Localizing the exponential test at j/n = 1

Uniform approximation by polynomials has already transferred the Abel
hypothesis to continuous tests. A triangular bump in the exponential
variable now detects a large deviation anywhere along the diagonal.
-/
noncomputable section
open Filter Topology Finset
namespace IsingBounds.Taub

theorem z_lower {n : ℕ} (hn : 0 < n) : 1/(2*(n:ℝ)) ≤ 1 - z n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn'' : (0:ℝ) < n := by positivity
  rw [z, Real.exp_neg]
  have h : (Real.exp (n:ℝ)⁻¹)⁻¹ ≤ ((n:ℝ)⁻¹ + 1)⁻¹ :=
    by simpa only [one_div] using one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp ((n:ℝ)⁻¹))
  apply le_trans _ (sub_le_sub_left h 1)
  field_simp
  nlinarith

def bump (δ : ℝ) (x : ℝ) := max 0 (δ - |x - Real.exp (-1)|)

/-- Within a fixed small relative distance of n, the test retains a fixed
amount of weight, for every n. -/
theorem bump_interval {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (n : ℕ), 0 < n → ∀ j ∈ Ico n (n + ⌈ρ*n⌉₊),
      Real.exp (-2) ≤ z n ^ j ∧ δ/2 ≤ bump δ (z n ^ j) := by
  obtain ⟨r, hr, hg⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_exp.continuousAt (x := -1)) (δ/2) (by positivity)
  refine ⟨min r 1, by positivity, ?_⟩
  intro n hn j hj
  obtain ⟨hjn, hjt⟩ := mem_Ico.mp hj
  have hn' : (0:ℝ) < n := by positivity
  have hlt : (j:ℝ) - n < min r 1 * n := by
    rw [← Nat.cast_sub hjn]
    exact Nat.lt_ceil.mp (by omega)
  have ha : -(j:ℝ) / n ≤ -1 := by
    rw [div_le_iff₀ hn']
    have hn'' : (n:ℝ) ≤ j := by exact_mod_cast hjn
    linarith
  have hb : -1 - min r 1 < -(j:ℝ) / n := by
    rw [lt_div_iff₀ hn']
    linarith
  rw [z_pow]
  constructor
  · exact Real.exp_le_exp.mpr (by linarith [min_le_right r 1])
  · have h := hg (x := -(j:ℝ)/n) (by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ha)]
      linarith [min_le_left r (1:ℝ)])
    rw [Real.dist_eq] at h
    exact le_max_of_le_right (by linarith)

/-- A nonzero value at j=n forces a nonzero continuous test. -/
theorem bump_detect {n : ℕ} (hn : 0 < n) {a : ℕ → ℝ} {B : ℝ}
    (ha : ∀ j, |a j| ≤ B * j)
    {ε δ ρ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hblock : ∀ j ∈ Ico n (n + ⌈ρ*n⌉₊),
      Real.exp (-2) ≤ z n ^ j ∧ δ/2 ≤ bump δ (z n ^ j))
    (hlocal : ∀ j, |z n ^ j - Real.exp (-1)| < δ → |a j - a n| ≤ ε/2 * n)
    (hlarge : ε * n ≤ |a n|) :
    ρ * ε * δ * Real.exp (-2) / 16 ≤ |test a (z n) (bump δ)| := by
  have hn' : (0:ℝ) < n := by positivity
  have hz := z_pos n
  obtain ⟨s,hs,ha'⟩ : ∃ s : ℝ, |s| = 1 ∧ s * a n = |a n| := by
    rcases le_total 0 (a n) with hp|hp
    · exact ⟨1, abs_one, by rw [abs_of_nonneg hp, one_mul]⟩
    · exact ⟨-1, by simp, by rw [abs_of_nonpos hp, neg_one_mul]⟩
  let u (j : ℕ) := s * term a (z n) (bump δ) j
  have sm : Summable u := (term_summable ha hz.le (z_lt hn)
    (f := bump δ) (by unfold bump; fun_prop)).mul_left s
  have hsign (j : ℕ) (hj : 0 < bump δ (z n ^ j)) : ε/2 * n ≤ s*a j := by
    have hb := hlocal j (by
      unfold bump at hj
      exact sub_pos.mp ((lt_max_iff.mp hj).resolve_left (lt_irrefl _)))
    have hh : -(ε/2 * n) ≤ s*(a j - a n) := by
      apply (abs_le.mp _).1
      rwa [abs_mul, hs, one_mul]
    linarith
  have hu (j : ℕ) : u j = (1-z n)^2 * (s*a j * z n ^ j) * bump δ (z n ^ j) := by
    unfold u term
    ring
  have hp (j : ℕ) : 0 ≤ u j := by
    rw [hu]
    rcases (le_max_left 0 (δ - |z n ^ j - Real.exp (-1)|)).eq_or_lt with h0 | h0
    · change 0 = bump δ (z n ^ j) at h0
      rw [← h0, mul_zero]
    · change 0 < bump δ (z n ^ j) at h0
      have hsa := (show 0 ≤ ε/2 * n by positivity).trans (hsign j h0)
      positivity
  let L := (1/(2*n:ℝ))^2 * (ε/2*n * Real.exp (-2)) * (δ/2)
  let S := Ico n (n + ⌈ρ*n⌉₊)
  calc
    _ = (ρ*n) * L := by unfold L; field_simp; ring
    _ ≤ (S.card : ℝ) * L := by
      apply mul_le_mul_of_nonneg_right _ (by unfold L; positivity)
      simpa only [S, Nat.card_Ico, Nat.add_sub_cancel_left] using Nat.le_ceil (ρ*n)
    _ = ∑ _j ∈ S, L := by simp [nsmul_eq_mul]
    _ ≤ ∑ j ∈ S, u j := by
      apply sum_le_sum
      intro j hj
      obtain ⟨h1,h2⟩ := hblock j hj
      have h3 := hsign j (lt_of_lt_of_le (by positivity) h2)
      rw [hu]
      unfold L
      have h4 := z_lower hn
      have h5 : 0 ≤ s*a j := le_trans (by positivity) h3
      have h6 : 0 ≤ bump δ (z n ^ j) := le_trans (by positivity) h2
      gcongr
    _ ≤ ∑' j, u j := sm.sum_le_tsum S (fun j _ => hp j)
    _ ≤ _ := by
      unfold u test
      rw [tsum_mul_left]
      apply (le_abs_self _).trans
      rw [abs_mul, hs, one_mul]

theorem diagonal {a : ℕ → ℕ → ℝ} {B : ℝ} (hB : 0 < B)
    (ha : ∀ n j, |a n j| ≤ B * j)
    (h : ∀ k : ℕ, Tendsto (fun n => abel (a n) (z n ^ (k+1))) atTop (𝓝 0))
    (loc : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 0 < n →
      ∀ j, |z n ^ j - Real.exp (-1)| < δ → |a n j - a n n| ≤ ε * n) :
    Tendsto (fun n => a n n / (n:ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hl⟩ := loc (ε/2) (by positivity)
  obtain ⟨ρ,hρ,hb⟩ := bump_interval hδ
  have h0 := Metric.tendsto_nhds.mp (test_continuous hB ha h (f := bump δ)
    (by unfold bump; fun_prop)) (ρ * ε * δ * Real.exp (-2) / 16) (by positivity)
  filter_upwards [h0, eventually_gt_atTop 0] with n hn hn'
  rw [Real.dist_eq, sub_zero] at hn
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (show 0 ≤ (n:ℝ) by positivity),
    div_lt_iff₀ (by positivity)]
  exact lt_of_not_ge fun hge =>
    hn.not_ge (bump_detect hn' (ha n) hε hδ hρ (hb n hn') (hl n hn') hge)

end IsingBounds.Taub
