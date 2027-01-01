import IsingBounds.Integration
import IsingBounds.Series
import IsingBounds.Spectrum

/-! Explicit pressure intervals, midpoint, and convergence on stabilized spectra. -/
noncomputable section
open Finset Set Filter Topology
namespace IsingBounds

theorem Box.interval (b : Box) {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    0 ≤ upper b.G n r - b.p r ∧ upper b.G n r - b.p r ≤ width n r :=
  integrate_filter b.p b.M b.G n hn b.p_cont b.p_zero b.p_deriv
    (fun t ht => filt_bounds b.w b.angle b.w_nonneg b.w_sum n hn t ht.1 ht.2
      (b.M_le_one t ht.1.le ht.2)) r hr

theorem Box.bounds (b : Box) (k : ℕ) : 0 ≤ D b.G k ∧ D b.G k ≤ 2*k :=
  D_bound b.w b.angle b.w_nonneg b.w_sum b.M_le_one k

theorem Box.series (b : Box) (n : ℕ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    |b.p r - seriesPartial b.G n r| ≤ seriesTail n r :=
  seriesPartial_error b.G b.p b.M b.p_zero b.p_cont b.p_deriv b.bounds
    (fun _ ht => D_hasSum b.w b.angle b.w_sum ht.1.le ht.2) n hr

theorem width_bound (n : ℕ) (hn : 0 < n) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    width n r ≤ 1/n := by
  have hr0 := hr.1
  have h : r^n ≤ 1 := pow_le_one₀ hr.1 hr.2
  unfold width
  field_simp
  linarith

theorem midpoint_error (p : ℝ) (G : ℕ → ℝ) (n : ℕ) (hn : 0 < n)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (h : 0 ≤ upper G n r - p ∧ upper G n r - p ≤ width n r) :
    |(upper G n r - width n r / 2) - p| ≤ width n r / 2 ∧
    width n r / 2 ≤ 1/(2*n) := by
  constructor
  · exact abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩
  · rw [show (1:ℝ)/(2*n) = (1/n)/2 by ring]
    exact div_le_div_of_nonneg_right (width_bound n hn hr) (by norm_num)

lemma D_congr {G H : ℕ → ℝ} {n : ℕ} (h : ∀ j < n, G j = H j) : D G n = D H n := by
  unfold D
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [h _ (by omega)]

theorem series_congr {G H : ℕ → ℝ} {n : ℕ} (h : ∀ j ≤ n, G j = H j) (r : ℝ) :
    seriesPartial G n r = seriesPartial H n r := by
  unfold seriesPartial
  apply Finset.sum_congr rfl
  intro k hk
  have := Finset.mem_range.mp hk
  rw [D_congr (G:=G) (H:=H) (n:=k+2) (fun i hi => h i (by omega))]

theorem upper_congr {G H : ℕ → ℝ} {n : ℕ} (h : ∀ j < n, G j = H j) (r : ℝ) :
    upper G n r = upper H n r := by
  have eq : density G n = density H n := by
    funext t
    unfold density
    congr 2
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [h _ (by omega)]
  rw [upper, upper, eq]

/-- Hypothesis of the local-limit theorem. No pressure convergence is assumed. -/
def Stable (b : ℕ → Box) (G : ℕ → ℝ) : Prop :=
  ∀ j, ∀ᶠ L in atTop, (b L).G j = G j

namespace Stable
variable {b : ℕ → Box} {G : ℕ → ℝ} (h : Stable b G)
include h

lemma stablePrefix (n : ℕ) : ∀ᶠ L in atTop, ∀ j < n, (b L).G j = G j := by
  simpa only [Finset.mem_range] using (eventually_all_finset (Finset.range n)
    (p := fun j L => (b L).G j = G j)).mpr (fun j _ => h j)

theorem bounds (n : ℕ) : 0 ≤ D G n ∧ D G n ≤ 2*n := by
  obtain ⟨L,hL⟩ := (h.stablePrefix n).exists
  rw [← D_congr hL]
  exact (b L).bounds n

lemma approx (n : ℕ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    ∀ᶠ L in atTop, |(b L).p r - seriesPartial G n r| ≤ seriesTail n r := by
  filter_upwards [h.stablePrefix (n+1)] with L hL
  rw [← series_congr (G:=(b L).G) (fun j hj => hL j (by omega)) r]
  exact (b L).series n hr

theorem limit_exists {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    ∃ x, Tendsto (fun L => (b L).p r) atTop (𝓝 x) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨n,hn⟩ := ((seriesTail_tendsto hr).eventually
    (gt_mem_nhds (show 0 < ε/2 by positivity))).exists
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.approx n hr)
  refine ⟨N, fun m hm k hk => ?_⟩
  simp only [Real.dist_eq]
  change seriesTail n r < ε/2 at hn
  rw [abs_lt]
  constructor <;> linarith [abs_le.mp (hN m hm),abs_le.mp (hN k hk)]

theorem interval {r x : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (hx : Tendsto (fun L => (b L).p r) atTop (𝓝 x)) {n : ℕ} (hn : 0 < n) :
    0 ≤ upper G n r - x ∧ upper G n r - x ≤ width n r := by
  apply (isClosed_Icc : IsClosed (Icc (0:ℝ) (width n r))).mem_of_tendsto
    ((tendsto_const_nhds (x:=upper G n r)).sub hx)
  filter_upwards [h.stablePrefix n] with L hL
  rw [← upper_congr hL]
  exact (b L).interval hn hr

theorem series {r x : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (hx : Tendsto (fun L => (b L).p r) atTop (𝓝 x)) (n : ℕ) :
    |x - seriesPartial G n r| ≤ seriesTail n r :=
  le_of_tendsto_of_tendsto (hx.sub (tendsto_const_nhds (x := seriesPartial G n r))).abs
    tendsto_const_nhds (h.approx n hr)

theorem series_limit {r x : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (hx : Tendsto (fun L => (b L).p r) atTop (𝓝 x)) :
    Tendsto (fun n => seriesPartial G n r) atTop (𝓝 x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (seriesTail_tendsto hr)
  intro n
  rw [dist_comm, Real.dist_eq]
  exact h.series hr hx n

theorem zero_field :
    Tendsto (fun L => (b L).p 1) atTop
      (𝓝 (3/4 - ∑' k : ℕ, D G (k+2) / (((k:ℝ)+1)*(k+2)*(k+3)))) := by
  have hr : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨x,hx⟩ := h.limit_exists hr
  rw [(seriesZero_hasSum_of_tendsto G (fun k => (h.bounds k).1)
    (h.series_limit hr hx)).tsum_eq, sub_sub_cancel]
  exact hx

end Stable
end IsingBounds
