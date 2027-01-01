import IsingBounds.Fejer

/-!
# Certified Fejér pressure series

Here `p` is pressure less the aligned contribution, as a function of fugacity.
The first `n` terms use D₂ through Dₙ₊₁, i.e. order `n+1` in the note.
Continuity handles the endpoint `r = 1` without differentiating at zero field.
-/
noncomputable section
open Finset Filter Topology
namespace IsingBounds

/-- Primitive of `(1-t)^2 t^k / 2`, normalized to vanish at zero. -/
def seriesWeight (k : ℕ) (r : ℝ) : ℝ :=
  (r^(k+1) / (k+1 : ℝ) - 2 * (r^(k+2) / (k+2 : ℝ)) +
    r^(k+3) / (k+3 : ℝ)) / 2

/-- Centered Fejér pressure sum through order `n+1`. -/
def seriesPartial (G : ℕ → ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ range n, ((k:ℝ) + 2 - D G (k+2)) * seriesWeight k r

/-- Tail bound `B_{n+1}` for the centered sum. -/
def seriesTail (n : ℕ) (r : ℝ) : ℝ :=
  (((n:ℝ)+2) * (r^(n+1) / (n+1 : ℝ)) -
    ((n:ℝ)+1) * (r^(n+2) / (n+2 : ℝ))) / 2

private def seriesSlope (G : ℕ → ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  ((k:ℝ) + 2 - D G (k+2)) * ((1-t)^2 * t^k / 2)

private def tailSlope (n : ℕ) (t : ℝ) : ℝ :=
  t^n * (((n:ℝ)+2) - ((n:ℝ)+1)*t) / 2

private theorem power_primitive (k : ℕ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => r^(k+1) / (k+1 : ℝ)) (t^k) t := by
  convert (hasDerivAt_pow (k+1) t).div_const (k+1 : ℝ) using 1
  simp [mul_div_cancel_left₀, show (k:ℝ)+1 ≠ 0 by positivity]

private theorem seriesWeight_deriv (k : ℕ) (t : ℝ) :
    HasDerivAt (seriesWeight k) ((1-t)^2 * t^k / 2) t := by
  have h := (((power_primitive k t).sub
    ((power_primitive (k+1) t).const_mul 2)).add
      (power_primitive (k+2) t)).div_const 2
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    show ∀ x : ℝ, x + 1 + 1 = x + 2 by intro x; ring,
    show ∀ x : ℝ, x + 2 + 1 = x + 3 by intro x; ring] at h
  convert h using 1
  · rfl
  · ring

private theorem seriesPartial_deriv (G : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (seriesPartial G n) (∑ k ∈ range n, seriesSlope G t k) t :=
  HasDerivAt.fun_sum (A := fun k r => ((k:ℝ)+2 - D G (k+2)) * seriesWeight k r)
    (A' := seriesSlope G t) (u := range n)
    (fun k _ => (seriesWeight_deriv k t).const_mul _)

private theorem seriesTail_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (seriesTail n) (tailSlope n t) t := by
  have h := (((power_primitive n t).const_mul ((n:ℝ)+2)).sub
    ((power_primitive (n+1) t).const_mul ((n:ℝ)+1))).div_const 2
  simp only [Nat.cast_add, Nat.cast_one,
    show ∀ x : ℝ, x + 1 + 1 = x + 2 by intro x; ring] at h
  convert h using 1
  · rfl
  · unfold tailSlope; ring

private theorem shifted_geometric {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) (c : ℝ) :
    HasSum (fun k : ℕ => ((k:ℝ)+c) * t^k) (t/(1-t)^2+c*(1-t)⁻¹) := by
  have h₁ := hasSum_coe_mul_geometric_of_norm_lt_one
    (r := t) (by rw [Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2)
  have h₂ := (hasSum_geometric_of_lt_one ht.1.le ht.2).mul_left c
  exact (h₁.add h₂).congr_fun (fun _ => add_mul _ _ _)

private theorem seriesSlope_sum (G : ℕ → ℝ) {t m : ℝ}
    (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (hm : HasSum (fun k : ℕ => D G (k+1) * t^k) (m / (1-t)^2)) :
    HasSum (seriesSlope G t) ((1-m)/(2*t)) := by
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have h := ((hasSum_nat_add_iff' 1).mpr ((shifted_geometric ht 1).sub hm)).mul_left
    ((1-t)^2/(2*t))
  convert h.congr_fun (g := seriesSlope G t) (by
    intro k
    simp only [seriesSlope, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
    ring) using 1
  simp [D]
  field_simp
  ring

private theorem tailSlope_sum (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasSum (fun k : ℕ => (((k+n:ℕ):ℝ)+2) * ((1-t)^2 * t^(k+n) / 2)) (tailSlope n t) := by
  have ht1 := (sub_pos.mpr ht.2).ne'
  have h := (shifted_geometric ht ((n:ℝ)+2)).mul_right ((1-t)^2 * t^n / 2)
  have heq : tailSlope n t = (t/(1-t)^2 + ((n:ℝ)+2) * (1-t)⁻¹) * ((1-t)^2 * t^n/2) := by
    unfold tailSlope
    field_simp
    ring
  rw [heq]
  refine h.congr_fun ?_
  intro k
  rw [Nat.cast_add, pow_add]
  ring

private theorem seriesSlope_error (G : ℕ → ℝ)
    (hb : ∀ k : ℕ, 0 ≤ D G k ∧ D G k ≤ 2*k) {t m : ℝ}
    (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (hm : HasSum (fun k : ℕ => D G (k+1) * t^k) (m / (1-t)^2)) (n : ℕ) :
    |(1-m)/(2*t) - ∑ k ∈ range n, seriesSlope G t k| ≤ tailSlope n t := by
  have h := (hasSum_nat_add_iff' n).mpr (seriesSlope_sum G ht hm)
  have h' := tailSlope_sum n ht
  have hx (k : ℕ) : 0 ≤ (1-t)^2 * t^(k+n) / 2 := by
    have := ht.1
    positivity
  refine abs_le.mpr ⟨neg_le_iff_add_nonneg.mpr ?_, sub_nonneg.mp ?_⟩
  · apply (h.add h').nonneg
    intro k
    simp only [seriesSlope, ← add_mul]
    apply mul_nonneg _ (hx k)
    have hD := (hb (k+n+2)).2
    push_cast at hD ⊢
    linarith
  · apply (h'.sub h).nonneg
    intro k
    simp only [seriesSlope, ← sub_mul]
    apply mul_nonneg _ (hx k)
    linarith [(hb (k+n+2)).1]

private theorem monotone_unit {f : ℝ → ℝ} (hc : ContinuousOn f (Set.Icc (0:ℝ) 1))
    (hd : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∃ d : ℝ, HasDerivAt f d t ∧ 0 ≤ d) :
    MonotoneOn f (Set.Icc (0:ℝ) 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
  · rw [interior_Icc]
    intro t ht
    obtain ⟨_, h, _⟩ := hd t ht
    exact h.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    obtain ⟨_, h, hp⟩ := hd t ht
    rw [h.deriv]
    exact hp

theorem seriesTail_mono (n : ℕ) :
    MonotoneOn (seriesTail n) (Set.Icc (0:ℝ) 1) := by
  apply monotone_unit (fun t _ => (seriesTail_deriv n t).continuousAt.continuousWithinAt)
  intro t ht
  refine ⟨_, seriesTail_deriv n t, ?_⟩
  have hs : 0 ≤ (n:ℝ) + 2 - ((n:ℝ)+1)*t := by
    nlinarith [ht.2, Nat.cast_nonneg (α := ℝ) n]
  exact div_nonneg (mul_nonneg (pow_nonneg ht.1.le _) hs) (by norm_num)

theorem seriesTail_lt (n : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    seriesTail n r < 1 / ((n:ℝ)+1) := by
  refine ((seriesTail_mono n) hr ⟨zero_le_one, le_rfl⟩ hr.2).trans_lt ?_
  simp only [seriesTail, one_pow]
  field_simp
  linarith

theorem seriesTail_tendsto {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => seriesTail n r) atTop (𝓝 0) := by
  refine squeeze_zero ?_ (fun n => (seriesTail_lt n hr).le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  have h := seriesTail_mono n ⟨le_rfl, zero_le_one⟩ hr hr.1
  simpa [show seriesTail n 0 = 0 by simp [seriesTail]] using h

section Pressure
variable (G : ℕ → ℝ) (p M : ℝ → ℝ)
variable (hp0 : p 0 = 0) (hpc : ContinuousOn p (Set.Icc (0:ℝ) 1))
variable (hpd : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt p ((1 - M t)/(2*t)) t)
variable (hb : ∀ k : ℕ, 0 ≤ D G k ∧ D G k ≤ 2*k)
variable (hm : ∀ t ∈ Set.Ioo (0:ℝ) 1,
  HasSum (fun k : ℕ => D G (k+1) * t^k) (M t / (1-t)^2))
include hp0 hpc hpd hb hm

/-- The explicit field-dependent error bound at every fugacity in [0,1]. -/
theorem seriesPartial_error (n : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    |p r - seriesPartial G n r| ≤ seriesTail n r := by
  have hc : ContinuousOn (seriesTail n) (Set.Icc (0:ℝ) 1) :=
    fun t _ => (seriesTail_deriv n t).continuousAt.continuousWithinAt
  have hc' : ContinuousOn (seriesPartial G n) (Set.Icc (0:ℝ) 1) :=
    fun t _ => (seriesPartial_deriv G n t).continuousAt.continuousWithinAt
  have hzero : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hz₁ : seriesTail n 0 = 0 := by simp [seriesTail]
  have hz₂ : seriesPartial G n 0 = 0 := by simp [seriesPartial, seriesWeight]
  apply abs_le.mpr
  constructor
  · have h : MonotoneOn (seriesTail n + (p - seriesPartial G n)) (Set.Icc (0:ℝ) 1) := by
      apply monotone_unit (hc.add (hpc.sub hc'))
      intro t ht
      refine ⟨_, (seriesTail_deriv n t).add ((hpd t ht).sub (seriesPartial_deriv G n t)), ?_⟩
      have h := (abs_le.mp (seriesSlope_error G hb ht (hm t ht) n)).1
      linarith
    have hl := h hzero hr hr.1
    simp only [Pi.add_apply, Pi.sub_apply, hp0, hz₁, hz₂] at hl
    linarith
  · have h : MonotoneOn (seriesTail n - (p - seriesPartial G n)) (Set.Icc (0:ℝ) 1) := by
      apply monotone_unit (hc.sub (hpc.sub hc'))
      intro t ht
      refine ⟨_, (seriesTail_deriv n t).sub ((hpd t ht).sub (seriesPartial_deriv G n t)), ?_⟩
      exact sub_nonneg.mpr (abs_le.mp (seriesSlope_error G hb ht (hm t ht) n)).2
    have hu := h hzero hr hr.1
    simp only [Pi.sub_apply, hp0, hz₁, hz₂] at hu
    linarith

/-- Uniform inverse-order bound for the centered Fejér pressure. -/
theorem seriesPartial_error_lt (n : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    |p r - seriesPartial G n r| < 1 / ((n:ℝ)+1) :=
  (seriesPartial_error G p M hp0 hpc hpd hb hm n hr).trans_lt (seriesTail_lt n hr)

/-- Exact pressure series, including zero field. -/
theorem seriesPartial_tendsto {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => seriesPartial G n r) atTop (𝓝 (p r)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (seriesTail_tendsto hr)
  intro n
  rw [dist_comm, Real.dist_eq]
  exact seriesPartial_error G p M hp0 hpc hpd hb hm n hr

end Pressure

theorem seriesWeight_nonneg (k : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ seriesWeight k r := by
  have h : MonotoneOn (seriesWeight k) (Set.Icc (0:ℝ) 1) := by
    apply monotone_unit (fun t _ => (seriesWeight_deriv k t).continuousAt.continuousWithinAt)
    intro t ht
    refine ⟨_, seriesWeight_deriv k t, ?_⟩
    have := ht.1
    positivity
  simpa [show seriesWeight k 0 = 0 by simp [seriesWeight]] using
    h ⟨le_rfl, zero_le_one⟩ hr hr.1

theorem seriesWeight_one (k : ℕ) :
    seriesWeight k 1 = 1 / (((k:ℝ)+1) * (k+2) * (k+3)) := by
  simp only [seriesWeight, one_pow]
  field_simp
  ring

theorem seriesTail_zero_order (r : ℝ) : seriesTail 0 r = r - r^2 / 4 := by
  simp only [seriesTail, Nat.cast_zero]
  ring

theorem seriesTail_step (n : ℕ) (r : ℝ) :
    seriesTail n r = ((n:ℝ)+2)*seriesWeight n r + seriesTail (n+1) r := by
  simp only [seriesTail, seriesWeight, Nat.cast_add, Nat.cast_one]
  ring

theorem seriesMajorant_sum (n : ℕ) (r : ℝ) :
    ∑ k ∈ range n, ((k:ℝ)+2) * seriesWeight k r = (r - r^2 / 4) - seriesTail n r := by
  induction n with
  | zero => simp [seriesTail_zero_order]
  | succ n ih =>
    rw [sum_range_succ, ih, seriesTail_step n r]
    ring

theorem seriesMajorant_hasSum {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun k : ℕ => ((k:ℝ)+2)*seriesWeight k r) (r - r^2 / 4) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun k => mul_nonneg
    (show (0:ℝ) ≤ (k:ℝ)+2 by positivity) (seriesWeight_nonneg k hr)) _).mpr ?_
  simp only [seriesMajorant_sum]
  simpa using (tendsto_const_nhds (x := r - r^2/4)).sub (seriesTail_tendsto hr)

/-- Algebraic relation between the centered and positive truncations. -/
theorem seriesRaw_sum (G : ℕ → ℝ) (n : ℕ) (r : ℝ) :
    ∑ k ∈ range n, D G (k+2) * seriesWeight k r =
      r - r^2/4 - seriesTail n r - seriesPartial G n r := by
  rw [← seriesMajorant_sum, seriesPartial, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  ring

/-- Convert the limit of centered sums to an absolutely convergent positive series.
This is useful also when passing from finite systems to the bulk. -/
theorem seriesRaw_hasSum_of_tendsto (G : ℕ → ℝ) {r x : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ k : ℕ, 0 ≤ D G k)
    (h : Tendsto (fun n => seriesPartial G n r) atTop (𝓝 x)) :
    HasSum (fun k : ℕ => D G (k+2) * seriesWeight k r) (r - r^2/4 - x) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg
    (fun k => mul_nonneg (hb (k+2)) (seriesWeight_nonneg k hr)) _).mpr ?_
  simp only [seriesRaw_sum]
  simpa using ((tendsto_const_nhds (x := r - r^2/4)).sub (seriesTail_tendsto hr)).sub h

theorem seriesZero_hasSum_of_tendsto (G : ℕ → ℝ) {x : ℝ}
    (hb : ∀ k : ℕ, 0 ≤ D G k)
    (h : Tendsto (fun n => seriesPartial G n 1) atTop (𝓝 x)) :
    HasSum (fun k : ℕ => D G (k+2) / (((k:ℝ)+1) * (k+2) * (k+3))) (3/4 - x) := by
  have hs := seriesRaw_hasSum_of_tendsto G ⟨zero_le_one, le_rfl⟩ hb h
  rw [show (1:ℝ) - 1^2/4 = 3/4 by norm_num] at hs
  exact hs.congr_fun (by intro k; rw [seriesWeight_one, mul_one_div])

section Series
variable (G : ℕ → ℝ) (p M : ℝ → ℝ)
variable (hp0 : p 0 = 0) (hpc : ContinuousOn p (Set.Icc (0:ℝ) 1))
variable (hpd : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt p ((1 - M t)/(2*t)) t)
variable (hb : ∀ k : ℕ, 0 ≤ D G k ∧ D G k ≤ 2*k)
variable (hm : ∀ t ∈ Set.Ioo (0:ℝ) 1,
  HasSum (fun k : ℕ => D G (k+1) * t^k) (M t / (1-t)^2))
include hp0 hpc hpd hb hm

/-- Positive-series truncation brackets pressure from above. -/
theorem seriesRaw_error (n : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    let raw := r - r^2/4 - ∑ k ∈ range n, D G (k+2) * seriesWeight k r
    0 ≤ raw - p r ∧ raw - p r ≤ 2 * seriesTail n r := by
  have h := abs_le.mp (seriesPartial_error G p M hp0 hpc hpd hb hm n hr)
  rw [seriesRaw_sum]
  dsimp
  constructor <;> linarith

theorem seriesRaw_hasSum {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun k : ℕ => D G (k+2) * seriesWeight k r) (r - r^2/4 - p r) :=
  seriesRaw_hasSum_of_tendsto G hr (fun k => (hb k).1)
    (seriesPartial_tendsto G p M hp0 hpc hpd hb hm hr)

/-- The centered pressure series converges absolutely. -/
theorem seriesPartial_hasSum {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun k : ℕ => ((k:ℝ)+2 - D G (k+2)) * seriesWeight k r) (p r) := by
  have h := (seriesMajorant_hasSum hr).sub (seriesRaw_hasSum G p M hp0 hpc hpd hb hm hr)
  rw [sub_sub_cancel] at h
  exact h.congr_fun (fun _ => sub_mul _ _ _)

/-- The rational zero-field series. -/
theorem seriesZero_hasSum :
    HasSum (fun k : ℕ => D G (k+2) / (((k:ℝ)+1) * (k+2) * (k+3))) (3/4 - p 1) :=
  seriesZero_hasSum_of_tendsto G (fun k => (hb k).1)
    (seriesPartial_tendsto G p M hp0 hpc hpd hb hm ⟨zero_le_one, le_rfl⟩)

theorem seriesZero_eq :
    p 1 = 3/4 - ∑' k : ℕ, D G (k+2) / (((k:ℝ)+1) * (k+2) * (k+3)) := by
  rw [(seriesZero_hasSum G p M hp0 hpc hpd hb hm).tsum_eq, sub_sub_cancel]

end Series
end IsingBounds
