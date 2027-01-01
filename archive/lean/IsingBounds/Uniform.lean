import IsingBounds.UniformMag

/-!
# The last-coefficient correction

With n input moments the order in the paper is n+1. For any stabilized
family, continuity of the coefficients and the spontaneous magnetization on
a compact parameter space suffices for the uniform little-o bound. All
fugacities in the closed interval are treated simultaneously.
-/
noncomputable section
open Filter Topology Finset Set
namespace IsingBounds

/-- Fill the entire missing tail with a single normalized square. -/
def fillTail (G : ℕ → ℝ) (c : ℝ) (n : ℕ) (r : ℝ) :=
  seriesPartial G n r + (1-c) * seriesTail n r

/-- The value called T_{n+1} in the text. -/
def corrected (G : ℕ → ℝ) (n : ℕ) (r : ℝ) :=
  fillTail G (D G (n+1) / ((n:ℝ)+1)) n r

theorem fillTail_step (G : ℕ → ℝ) (c : ℝ) (n : ℕ) (r : ℝ) :
    fillTail G c (n+1) r - fillTail G c n r =
      (c - D G (n+2) / ((n:ℝ)+2)) * (((n:ℝ)+2)*seriesWeight n r) := by
  unfold fillTail seriesPartial
  rw [sum_range_succ, seriesTail_step n]
  field_simp
  ring

/-- A finite estimate, valid before taking any limits. -/
theorem fillTail_finite {G : ℕ → ℝ} {c ε : ℝ} {n : ℕ}
    (hb : ∀ j : ℕ, n+2 ≤ j → |D G j / j - c| ≤ ε)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (k : ℕ) (hk : n ≤ k) :
    |fillTail G c k r - fillTail G c n r| ≤ ε * (seriesTail n r - seriesTail k r) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hs : |fillTail G c (k+1) r - fillTail G c k r| ≤
        ε * (((k:ℝ)+2)*seriesWeight k r) := by
      have hp := mul_nonneg (show (0:ℝ) ≤ (k:ℝ)+2 by positivity)
        (seriesWeight_nonneg k hr)
      rw [fillTail_step, abs_mul, abs_of_nonneg hp, abs_sub_comm]
      apply mul_le_mul_of_nonneg_right _ hp
      simpa only [Nat.cast_add, Nat.cast_ofNat] using hb (k+2) (by omega)
    refine (abs_sub_le _ (fillTail G c k r) _).trans ((add_le_add hs ih).trans ?_)
    rw [seriesTail_step k]
    exact le_of_eq (by ring)

theorem fillTail_error {G : ℕ → ℝ} {c ε : ℝ} {n : ℕ}
    (hb : ∀ j : ℕ, n+2 ≤ j → |D G j / j - c| ≤ ε)
    {r p : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (hp : Tendsto (fun k => seriesPartial G k r) atTop (𝓝 p)) :
    |p - fillTail G c n r| ≤ ε * seriesTail n r := by
  have ht := seriesTail_tendsto hr
  have hf : Tendsto (fun k => fillTail G c k r) atTop (𝓝 p) := by
    simpa only [fillTail, mul_zero, add_zero] using hp.add (ht.const_mul (1-c))
  have hu : Tendsto (fun k => ε * (seriesTail n r - seriesTail k r)) atTop
      (𝓝 (ε * seriesTail n r)) := by
    simpa only [sub_zero] using (ht.const_sub (seriesTail n r)).const_mul ε
  apply le_of_tendsto_of_tendsto (hf.sub_const (fillTail G c n r)).abs hu
  filter_upwards [eventually_ge_atTop n] with k hk
  exact fillTail_finite hb hr k hk

theorem corrected_error {G : ℕ → ℝ} {c ε : ℝ} {n : ℕ}
    (hb : ∀ j : ℕ, n+1 ≤ j → |D G j / j - c| ≤ ε)
    {r p : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (hp : Tendsto (fun k => seriesPartial G k r) atTop (𝓝 p)) :
    |p - corrected G n r| ≤ (ε+ε) * seriesTail n r := by
  apply fillTail_error _ hr hp
  intro j hj
  refine (abs_sub_le _ c _).trans (add_le_add (hb j (by omega)) ?_)
  rw [abs_sub_comm]
  simpa only [Nat.cast_add, Nat.cast_one] using hb (n+1) le_rfl

/-- The omitted weight at zero field, scaled by the order. -/
theorem scaled_tail_at_one (n : ℕ) :
    ((n:ℝ)+1) * seriesTail n 1 = 1 - 1 / (2*((n:ℝ)+2)) := by
  simp only [seriesTail, one_pow]
  field_simp
  ring

/-- Projection onto a certified interval cannot enlarge the error. -/
theorem clip_error {u p w : ℝ} (h : 0 ≤ u - p ∧ u - p ≤ w) (q : ℝ) :
    |p - max (u-w) (min u q)| ≤ |p-q| := by
  have a : u - w ≤ p := by linarith [h.2]
  have b : p ≤ u := by linarith [h.1]
  rcases le_total q (u-w) with hq | hq
  · rw [min_eq_right (hq.trans (a.trans b)), max_eq_left hq,
      abs_of_nonneg (sub_nonneg.mpr a), abs_of_nonneg (sub_nonneg.mpr (hq.trans a))]
    linarith
  rcases le_total q u with hq' | hq'
  · rw [min_eq_right hq', max_eq_right hq]
  · rw [min_eq_left hq', max_eq_right (a.trans b), abs_of_nonpos (sub_nonpos.mpr b),
      abs_of_nonpos (sub_nonpos.mpr (b.trans hq'))]
    linarith

section Families
variable {α : Type*} {b : α → ℕ → Box} {G : α → ℕ → ℝ}
    (hs : ∀ x, Stable (b x) (G x))
include hs

/-- Uniform little-o from a uniform magnetization limit, with no topology
required on the family. The pressure limit exists by Stable.limit_exists. -/
theorem uniform_correction_of_abel
    (hab : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[<] 1, ∀ x,
      |bulkMag (G x) t - spontaneous (G x)| < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x, ∀ r ∈ Icc (0:ℝ) 1, ∀ p : ℝ,
      Tendsto (fun L => (b x L).p r) atTop (𝓝 p) →
      ((n:ℝ)+1) * |p - corrected (G x) n r| < ε := by
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (uniform_of_abel hs hab (ε/2) (by positivity))
  filter_upwards [eventually_ge_atTop N] with n hn x r hr p hp
  have hb : ∀ j : ℕ, n+1 ≤ j → |D (G x) j / j - spontaneous (G x)| ≤ ε/2 :=
    fun j hj => (hN j (by omega) x).le
  have he := corrected_error hb hr ((hs x).series_limit hr hp)
  rw [add_halves] at he
  calc
    _ ≤ ((n:ℝ)+1) * (ε * seriesTail n r) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ < ((n:ℝ)+1) * (ε * (1 / ((n:ℝ)+1))) := by
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (seriesTail_lt n hr) hε)
        (by positivity)
    _ = _ := by field_simp

variable [TopologicalSpace α] [CompactSpace α]
    (hg : ∀ j, Continuous (fun x => G x j))
    (hm : Continuous (fun x => spontaneous (G x)))
include hg hm

/-- Jointly uniform over all real fields and all parameters in the
compact family, including its critical parameters. -/
theorem uniform_correction :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x, ∀ r ∈ Icc (0:ℝ) 1, ∀ p : ℝ,
      Tendsto (fun L => (b x L).p r) atTop (𝓝 p) →
      ((n:ℝ)+1) * |p - corrected (G x) n r| < ε :=
  uniform_correction_of_abel hs (uniform_magnetization hs hg hm)

/-- An equivalent form for parameters and fields that vary with order. -/
theorem correction_sequence (x : ℕ → α) (r p : ℕ → ℝ)
    (hr : ∀ n, r n ∈ Icc (0:ℝ) 1)
    (hp : ∀ n, Tendsto (fun L => (b (x n) L).p (r n)) atTop (𝓝 (p n))) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1) * (p n - corrected (G (x n)) n (r n))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [uniform_correction hs hg hm ε hε] with n hn
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)]
  exact hn _ _ (hr n) _ (hp n)

/-- The leading error of the positive zero-field truncation is the
spontaneous magnetization divided by the order, uniformly in the family. -/
theorem uniform_raw_limit :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x, ∀ p : ℝ,
      Tendsto (fun L => (b x L).p 1) atTop (𝓝 p) →
      |((n:ℝ)+1) * (fillTail (G x) 0 n 1 - p) - spontaneous (G x)| < ε := by
  intro ε hε
  have hd : 0 < ε/2 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (uniform_fejer hs hg hm (ε/2) hd)
  filter_upwards [eventually_ge_atTop N, tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hd)] with n hn hsmall x p hp
  let m := spontaneous (G x)
  have hm' : m ∈ Icc (0:ℝ) 1 := (hs x).spontaneous_bounds
  have hr : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hb : ∀ j : ℕ, n+2 ≤ j → |D (G x) j / j - m| ≤ ε/2 :=
    fun j hj => (hN j (by omega) x).le
  have he := fillTail_error hb hr ((hs x).series_limit hr hp)
  have hscale : |((n:ℝ)+1) * (p - fillTail (G x) m n 1)| < ε/2 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)]
    calc
      _ ≤ ((n:ℝ)+1) * (ε/2 * seriesTail n 1) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ < ((n:ℝ)+1) * (ε/2 * (1 / ((n:ℝ)+1))) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (seriesTail_lt n hr) hd) (by positivity)
      _ = ε/2 := by field_simp
  have ht : |m * (1 / (2*((n:ℝ)+2)))| < ε/2 := by
    rw [abs_of_nonneg (mul_nonneg hm'.1 (by positivity))]
    have h1 := hm'.2
    calc
      _ ≤ 1 * (1 / ((n:ℝ)+1)) := by gcongr; linarith
      _ < ε/2 := by rw [one_mul]; exact hsmall
  have eq : ((n:ℝ)+1) * (fillTail (G x) 0 n 1 - p) - m =
      -((n:ℝ)+1) * (p - fillTail (G x) m n 1) - m * (1 / (2*((n:ℝ)+2))) := by
    unfold fillTail
    linear_combination m * scaled_tail_at_one n
  rw [eq, neg_mul]
  rw [abs_lt]
  constructor <;> linarith [abs_lt.mp hscale, abs_lt.mp ht]

end Families
end IsingBounds
