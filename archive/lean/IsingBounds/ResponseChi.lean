import IsingBounds.Response

/-!
# Comparison with the response at arbitrary positive field

Here q = (1−t)/(1+t) is the hyperbolic tangent of the field. These inequalities
permit a comparison with the zero-field limit by first taking t to one for
fixed n, or by taking n to infinity at fixed t.
-/
noncomputable section
open Finset Filter Topology
namespace IsingBounds
namespace Response

private def q (t : ℝ) := (1-t)/(1+t)
private def B (t θ : ℝ) := v θ + (q t)^2 * (1-v θ)

private theorem q_pos {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) : 0 < q t :=
  div_pos (sub_pos.mpr ht.2) (add_pos zero_lt_one ht.1)

private theorem B_ge_q (θ : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    (q t)^2 ≤ B t θ := by
  have hq : q t ≤ 1 := (div_le_one (add_pos zero_lt_one ht.1)).mpr (by linarith [ht.1])
  have hq2 : (q t)^2 ≤ 1 := by nlinarith [q_pos ht]
  unfold B
  linarith [mul_nonneg (v_nonneg θ) (sub_nonneg.mpr hq2)]

private theorem poisson_B (θ : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    poisson t θ / q t * B t θ = 1 := by
  have h₀ := ht.1
  rw [poisson, div_mul_eq_mul_div, div_eq_iff (q_pos ht).ne', one_mul,
    div_mul_eq_mul_div, div_eq_iff (den_pos θ ht).ne']
  unfold B q v
  field_simp
  ring

private theorem J_le_chi (θ : ℝ) {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    J θ n ≤ (1 + (q t)^2*(n:ℝ)^2) * (poisson t θ / q t) := by
  have hp := (sq_pos_of_pos (q_pos ht)).trans_le (B_ge_q θ ht)
  have hj : J θ n * (1-v θ) ≤ (n:ℝ)^2 := by
    linarith [J_le θ hn, mul_nonneg (J_nonneg θ n) (v_nonneg θ), sq_nonneg (n:ℝ)]
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc (1 + _), poisson_B θ ht]
  unfold B
  linarith [scaled_le_one θ hn, mul_le_mul_of_nonneg_left hj (sq_nonneg (q t))]

private theorem chi_le_J (θ : ℝ) {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    poisson t θ / q t ≤ J θ n + fejerD θ n / ((n:ℝ)^2*(q t)^2) := by
  have hq := q_pos ht
  have hb : v θ ≤ B t θ :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (v_le_one θ)))
  apply le_of_mul_le_mul_right _ ((sq_pos_of_pos hq).trans_le (B_ge_q θ ht))
  rw [poisson_B θ ht, add_mul]
  calc
    _ = J θ n * v θ + fejerD θ n / ((n:ℝ)^2*(q t)^2) * (q t)^2 := by
      rw [mul_comm (J θ n), identity θ hn]
      field_simp
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hb (J_nonneg θ n))
      (mul_le_mul_of_nonneg_left (B_ge_q θ ht)
        (div_nonneg (fejerD_nonneg θ n) (by positivity)))

theorem finite_X_le_chi (b : Box) {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    X b.G n ≤ (1 + ((1-t)/(1+t))^2 * (n:ℝ)^2) * (b.M t / ((1-t)/(1+t))) := by
  rw [Box.G, X_moment b.w b.angle b.w_sum, Box.M, mag, sum_div, mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_div_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (J_le_chi (b.angle i) hn ht) (b.w_nonneg i)

theorem finite_chi_le_X (b : Box) {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    b.M t / ((1-t)/(1+t)) ≤ X b.G n + 2/((n:ℝ) * ((1-t)/(1+t))^2) := by
  have hq := q_pos ht
  calc
    _ ≤ X b.G n + D b.G n / ((n:ℝ)^2*(q t)^2) := by
      rw [Box.G, X_moment b.w b.angle b.w_sum, D_moment b.w b.angle b.w_sum,
        Box.M, mag, sum_div, sum_div, ← sum_add_distrib]
      apply sum_le_sum
      intro i _
      rw [mul_div_assoc, mul_div_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (chi_le_J (b.angle i) hn ht) (b.w_nonneg i)
    _ ≤ X b.G n + 2*(n:ℝ) / ((n:ℝ)^2*(q t)^2) :=
      add_le_add le_rfl (div_le_div_of_nonneg_right (b.bounds n).2 (by positivity))
    _ = X b.G n + 2/((n:ℝ) * (q t)^2) := by field_simp

private theorem poisson_mono (θ : ℝ) {t u : ℝ}
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (hu : u ∈ Set.Ioo (0:ℝ) 1) (htu : t ≤ u) :
    poisson t θ / q t ≤ poisson u θ / q u := by
  have hq : q u ≤ q t := by
    rw [q, q, div_le_div_iff₀ (add_pos zero_lt_one hu.1) (add_pos zero_lt_one ht.1)]
    linarith
  have hb : B u θ ≤ B t θ :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (q_pos hu).le hq 2)
      (sub_nonneg.mpr (v_le_one θ)))
  have hbt := (sq_pos_of_pos (q_pos ht)).trans_le (B_ge_q θ ht)
  have hbu := (sq_pos_of_pos (q_pos hu)).trans_le (B_ge_q θ hu)
  rw [(eq_div_iff hbt.ne').mpr (poisson_B θ ht),
    (eq_div_iff hbu.ne').mpr (poisson_B θ hu)]
  exact one_div_le_one_div_of_le hbu hb

theorem finite_chi_mono (b : Box) {t u : ℝ}
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (hu : u ∈ Set.Ioo (0:ℝ) 1) (htu : t ≤ u) :
    b.M t / ((1-t)/(1+t)) ≤ b.M u / ((1-u)/(1+u)) := by
  rw [Box.M, mag, mag, sum_div, sum_div]
  apply sum_le_sum
  intro i _
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (poisson_mono (b.angle i) ht hu htu) (b.w_nonneg i)

end Response

namespace Stable
variable {b : ℕ → Box} {G : ℕ → ℝ} (h : Stable b G)
include h

theorem X_lt_chi {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    X G n ≤ (1 + ((1-t)/(1+t))^2 * (n:ℝ)^2) * (bulkMag G t / ((1-t)/(1+t))) := by
  apply ge_of_tendsto (((h.magLimit ht).div_const ((1-t)/(1+t))).const_mul _)
  filter_upwards [h.X_eventually n] with L hL
  rw [← hL]
  exact Response.finite_X_le_chi (b L) hn ht

theorem chi_lt_X {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    bulkMag G t / ((1-t)/(1+t)) ≤ X G n + 2/((n:ℝ) * ((1-t)/(1+t))^2) := by
  apply le_of_tendsto ((h.magLimit ht).div_const ((1-t)/(1+t)))
  filter_upwards [h.X_eventually n] with L hL
  rw [← hL]
  exact Response.finite_chi_le_X (b L) hn ht

theorem chi_mono :
    MonotoneOn (fun t => bulkMag G t / ((1-t)/(1+t))) (Set.Ioo (0:ℝ) 1) := by
  intro t ht u hu htu
  apply le_of_tendsto_of_tendsto ((h.magLimit ht).div_const ((1-t)/(1+t)))
    ((h.magLimit hu).div_const ((1-u)/(1+u)))
  exact Eventually.of_forall fun L => Response.finite_chi_mono (b L) ht hu htu

theorem chi_limit_exists :
    Tendsto (fun t => bulkMag G t / ((1-t)/(1+t))) (𝓝[<] 1) atTop ∨
    ∃ χ : ℝ, Tendsto (fun t => bulkMag G t / ((1-t)/(1+t))) (𝓝[<] 1) (𝓝 χ) := by
  have hm : Monotone (fun t : Set.Ioo (0:ℝ) 1 => bulkMag G t / ((1-t.val)/(1+t.val))) :=
    fun x y hxy => h.chi_mono x.2 y.2 hxy
  rcases tendsto_atTop_of_monotone hm with H | ⟨χ,H⟩
  · exact Or.inl ((tendsto_comp_coe_Ioo_atTop (show (0:ℝ) < 1 by norm_num)).mp H)
  · exact Or.inr ⟨χ,(tendsto_comp_coe_Ioo_atTop (show (0:ℝ) < 1 by norm_num)).mp H⟩

/-- Every strict lower bound on one positive-field response holds eventually
for the entire sequence. -/
theorem X_eventually_gt {a t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (ha : a < bulkMag G t / ((1-t)/(1+t))) : ∀ᶠ n in atTop, a < X G n := by
  have hq : 0 < (1-t)/(1+t) := div_pos (sub_pos.mpr ht.2) (add_pos zero_lt_one ht.1)
  have hlim : Tendsto (fun n : ℕ => 2/((n:ℝ)*((1-t)/(1+t))^2)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hq)).const_div_atTop 2
  filter_upwards [eventually_gt_atTop 0,
    hlim.eventually (gt_mem_nhds (sub_pos.mpr ha))] with n hn hs
  linarith [h.chi_lt_X hn ht]

theorem X_le_chi_limit {χ : ℝ}
    (hc : Tendsto (fun t => bulkMag G t / ((1-t)/(1+t))) (𝓝[<] 1) (𝓝 χ))
    {n : ℕ} (hn : 0 < n) : X G n ≤ χ := by
  have hf : Tendsto (fun t : ℝ => 1 + ((1-t)/(1+t))^2 * (n:ℝ)^2)
      (𝓝[<] 1) (𝓝 1) := by
    have hc' : ContinuousAt (fun t : ℝ => 1 + ((1-t)/(1+t))^2 * (n:ℝ)^2) 1 := by
      fun_prop (disch := norm_num)
    simpa using hc'.continuousWithinAt (s := Set.Iio 1) |>.tendsto
  rw [← one_mul χ]
  apply ge_of_tendsto (hf.mul hc)
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
  exact h.X_lt_chi hn ht

theorem X_tendsto_chi {χ : ℝ}
    (hc : Tendsto (fun t => bulkMag G t / ((1-t)/(1+t))) (𝓝[<] 1) (𝓝 χ)) :
    Tendsto (X G) atTop (𝓝 χ) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨t, ht, ha'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num))).and
      (hc.eventually (lt_mem_nhds ha))).exists
    exact h.X_eventually_gt ht ha'
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (h.X_le_chi_limit hc hn).trans_lt ha

theorem X_tendsto_infty
    (hc : Tendsto (fun t => bulkMag G t / ((1-t)/(1+t))) (𝓝[<] 1) atTop) :
    Tendsto (X G) atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  obtain ⟨t, ht, ha'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num))).and
    (hc.eventually (eventually_gt_atTop a))).exists
  exact (h.X_eventually_gt ht ha').mono (fun _ h' => h'.le)

/-- The full response sequence and the small-field response always converge
to the same limit, finite or infinite. -/
theorem response_limit :
    (Tendsto (fun t => bulkMag G t / ((1-t)/(1+t))) (𝓝[<] 1) atTop ∧
      Tendsto (X G) atTop atTop) ∨
    ∃ χ : ℝ, Tendsto (fun t => bulkMag G t / ((1-t)/(1+t))) (𝓝[<] 1) (𝓝 χ) ∧
      Tendsto (X G) atTop (𝓝 χ) := by
  rcases h.chi_limit_exists with hc | ⟨χ,hc⟩
  · exact Or.inl ⟨hc,h.X_tendsto_infty hc⟩
  · exact Or.inr ⟨χ,hc,h.X_tendsto_chi hc⟩

/-- A finite unconnected susceptibility forces zero spontaneous magnetization. -/
theorem spontaneous_zero_of_finite_chi {χ : ℝ}
    (hc : Tendsto (fun t => bulkMag G t / ((1-t)/(1+t))) (𝓝[<] 1) (𝓝 χ)) :
    spontaneous G = 0 := by
  have hq : Tendsto (fun t : ℝ => (1-t)/(1+t)) (𝓝[<] 1) (𝓝 0) := by
    have hc' : ContinuousAt (fun t : ℝ => (1-t)/(1+t)) 1 := by
      fun_prop (disch := norm_num)
    simpa using hc'.continuousWithinAt (s := Set.Iio 1) |>.tendsto
  have hz : Tendsto (bulkMag G) (𝓝[<] 1) (𝓝 (χ*0)) := by
    apply (hc.mul hq).congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
    exact div_mul_cancel₀ _ (div_pos (sub_pos.mpr ht.2) (add_pos zero_lt_one ht.1)).ne'
  simpa using tendsto_nhds_unique h.mag_boundary hz

theorem response_ordered (hm : 0 < spontaneous G) :
    Tendsto (fun t => bulkMag G t / ((1-t)/(1+t))) (𝓝[<] 1) atTop ∧
    Tendsto (X G) atTop atTop := by
  rcases h.response_limit with H | ⟨χ,hc,_⟩
  · exact H
  · exact (hm.ne' (h.spontaneous_zero_of_finite_chi hc)).elim

end Stable
end IsingBounds
