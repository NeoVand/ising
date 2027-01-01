import IsingBounds.UniformTorus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# The field derivative of the thermodynamic pressure

On every positive-field interval the finite-volume secant slope lies
between the two endpoint magnetizations. The limits at fixed endpoints
preserve these inequalities. The limiting magnetization is continuous
at positive field by domination of its series, so the slopes determine
the derivative. The field Lipschitz estimate handles the origin.
-/
noncomputable section
open Filter Topology Set
namespace IsingBounds

theorem Stable.bulkMag_continuousAt {b : ℕ → Box} {G : ℕ → ℝ}
    (h : Stable b G) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (bulkMag G) t := by
  obtain ⟨s, hts, hs⟩ := exists_between ht.2
  have hs0 := ht.1.trans hts
  have hsum := ((Taub.first_moment hs0.le hs).summable.add
    (summable_geometric_of_lt_one hs0.le hs)).mul_left 2
  have htsum : ContinuousAt (fun x : ℝ => ∑' j : ℕ, D G (j+1) * x^j) t := by
    apply tendsto_tsum_of_dominated_convergence hsum
    · intro j
      exact (show Continuous (fun x : ℝ => D G (j+1) * x^j) by fun_prop).continuousAt
    filter_upwards [Ioo_mem_nhds ht.1 hts] with x hx j
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h.bounds _).1 (pow_nonneg hx.1.le _))]
    calc
      _ ≤ 2*((j+1:ℕ):ℝ) * s^j := mul_le_mul (h.bounds _).2
        (pow_le_pow_left₀ hx.1.le hx.2.le _) (pow_nonneg hx.1.le _) (by positivity)
      _ = _ := by push_cast; ring
  exact (show ContinuousAt (fun x : ℝ => (1-x)^2) t by fun_prop).mul htsum

namespace Torus
open Local

private theorem interior {h : ℝ} (hh : 0 < h) : Real.exp (-2*h) ∈ Ioo (0:ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩

theorem pressure_continuous (K : ℝ) (L : ℕ) :
    Continuous (fun h => pressure K h L) := by
  have hZ : Continuous (fun h => spinZ K h L) := by
    unfold spinZ
    fun_prop
  apply Continuous.div_const
  apply hZ.log
  intro h
  exact (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'

theorem pressure_derivative (K : ℝ) (hK : 0 ≤ K) {h : ℝ} (hh : 0 < h) (L : ℕ) :
    HasDerivAt (fun y => pressure K y L) ((cubes K hK L).M (Real.exp (-2*h))) h := by
  have hr : HasDerivAt (fun y : ℝ => Real.exp (-2*y)) (Real.exp (-2*h)*(-2)) h := by
    simpa using ((hasDerivAt_id' h).const_mul (-2)).exp
  have hp := ((cubes K hK L).p_deriv _ (interior hh)).comp h hr
  have hd := ((hasDerivAt_id' h).const_add (3*K)).fun_add hp
  have he (m : ℝ) : 1 + (1-m)/(2*Real.exp (-2*h)) * (Real.exp (-2*h)*(-2)) = m := by
    field_simp
    ring
  rw [he] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hh] with y hy
  simp only [pressure_eq K y hK L, abs_of_pos (show 0 < y from hy), Function.comp_apply]

private theorem finite_secant (K : ℝ) (hK : 0 ≤ K) (L : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ c ∈ Ioo a b, (cubes K hK L).M (Real.exp (-2*c)) =
      (pressure K b L - pressure K a L) / (b-a) :=
  exists_hasDerivAt_eq_slope (fun y => pressure K y L)
    (fun y => (cubes K hK L).M (Real.exp (-2*y))) hab
    (pressure_continuous K L).continuousOn
    (fun _ hy => pressure_derivative K hK (ha.trans_lt hy.1) L)

private theorem finite_monotone (B : Box) {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    B.M (Real.exp (-2*x)) ≤ B.M (Real.exp (-2*y)) :=
  B.M_antitone (interior (hx.trans hxy)) (interior hx) (Real.exp_le_exp.mpr (by linarith))

/-- Convexity bounds after the volume limit. -/
theorem bulk_secant (K : ℝ) (hK : 0 ≤ K) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let G := localG (Real.exp (-2*K))
    bulkMag G (Real.exp (-2*a)) ≤ slope (bulk K) a b ∧
      slope (bulk K) a b ≤ bulkMag G (Real.exp (-2*b)) := by
  dsimp only
  rw [slope_def_field]
  have h := (cubes_cubicFamily K hK).stable
  have hp := ((pressure_tendsto K b hK).sub (pressure_tendsto K a hK)).div_const (b-a)
  constructor
  · apply le_of_tendsto_of_tendsto (h.magLimit (interior ha)) hp
    filter_upwards with L
    obtain ⟨c,hc,e⟩ := finite_secant K hK L ha.le hab
    rw [← e]
    exact finite_monotone _ ha hc.1
  · apply le_of_tendsto_of_tendsto hp (h.magLimit (interior (ha.trans hab)))
    filter_upwards with L
    obtain ⟨c,hc,e⟩ := finite_secant K hK L ha.le hab
    rw [← e]
    exact finite_monotone _ (ha.trans hc.1) hc.2

/-- At positive field the bulk pressure has precisely the Abel derivative. -/
theorem bulk_derivative (K : ℝ) (hK : 0 ≤ K) {h : ℝ} (hh : 0 < h) :
    HasDerivAt (bulk K) (bulkMag (localG (Real.exp (-2*K))) (Real.exp (-2*h))) h := by
  have hc : ContinuousAt (fun y => bulkMag (localG (Real.exp (-2*K))) (Real.exp (-2*y))) h :=
    ((cubes_cubicFamily K hK).stable.bulkMag_continuousAt (interior hh)).comp
      (f := fun y : ℝ => Real.exp (-2*y)) (x := h)
      (show ContinuousAt (fun y : ℝ => Real.exp (-2*y)) h by fun_prop)
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto) tendsto_const_nhds
    · filter_upwards [Ioo_mem_nhdsLT hh] with a ha
      rw [slope_comm]
      exact (bulk_secant K hK ha.1 ha.2).1
    · filter_upwards [Ioo_mem_nhdsLT hh] with a ha
      rw [slope_comm]
      exact (bulk_secant K hK ha.1 ha.2).2
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto)
    · filter_upwards [self_mem_nhdsWithin] with b hb
      exact (bulk_secant K hK hh hb).1
    · filter_upwards [self_mem_nhdsWithin] with b hb
      exact (bulk_secant K hK hh hb).2

theorem bulk_deriv_tendsto (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (deriv (bulk K)) (𝓝[>] 0) (𝓝 (spontaneous (localG (Real.exp (-2*K))))) := by
  have hr : Tendsto (fun h : ℝ => Real.exp (-2*h)) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa only [mul_zero, Real.exp_zero] using
        (show Continuous (fun h : ℝ => Real.exp (-2*h)) by fun_prop).continuousAt
          (x := (0:ℝ)) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact (interior hh).2
  apply ((cubes_cubicFamily K hK).stable.mag_boundary.comp hr).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (bulk_derivative K hK hh).deriv.symm

private theorem pressure_increment (K : ℝ) (hK : 0 ≤ K) {h : ℝ} (hh : 0 < h) (L : ℕ) :
    pressure K h L ∈ Icc (pressure K 0 L) (pressure K 0 L + h) := by
  obtain ⟨c,hc,he⟩ := finite_secant K hK L le_rfl hh
  rw [sub_zero] at he
  let B := cubes K hK L
  have hc' := interior hc.1
  have hll : 0 ≤ B.M (Real.exp (-2*c)) := by
    rw [Box.M, ← D_mag B.w B.angle B.w_sum hc'.1.le hc'.2]
    apply mul_nonneg (sq_nonneg _)
    exact tsum_nonneg (fun i => mul_nonneg (B.bounds (i+1)).1 (pow_nonneg hc'.1.le i))
  have huu := B.M_le_one _ hc'.1.le hc'.2
  change B.M (Real.exp (-2*c)) = _ at he
  rw [eq_div_iff hh.ne'] at he
  constructor <;> linarith [mul_nonneg hll hh.le, mul_le_mul_of_nonneg_right huu hh.le]

theorem bulk_right_continuous (K : ℝ) (hK : 0 ≤ K) :
    ContinuousWithinAt (bulk K) (Ioi 0) 0 := by
  have hi (h : ℝ) (hh : 0 < h) : bulk K h ∈ Icc (bulk K 0) (bulk K 0 + h) := by
    constructor
    · apply le_of_tendsto_of_tendsto (pressure_tendsto K 0 hK) (pressure_tendsto K h hK)
      exact Eventually.of_forall fun L => (pressure_increment K hK hh L).1
    · apply le_of_tendsto_of_tendsto (pressure_tendsto K h hK)
        ((pressure_tendsto K 0 hK).add_const h)
      exact Eventually.of_forall fun L => (pressure_increment K hK hh L).2
  have ht : Tendsto (fun h : ℝ => bulk K 0 + h) (𝓝[>] 0) (𝓝 (bulk K 0)) := by
    have hi' : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [add_zero] using hi'.const_add (bulk K 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [self_mem_nhdsWithin] with h hh using (hi h hh).1
  · filter_upwards [self_mem_nhdsWithin] with h hh using (hi h hh).2

/-- The zero-field right derivative equals the spontaneous magnetization.
The infinite-volume limit precedes this derivative. -/
theorem bulk_right_derivative (K : ℝ) (hK : 0 ≤ K) :
    HasDerivWithinAt (bulk K) (spontaneous (localG (Real.exp (-2*K)))) (Ici 0) 0 :=
  hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun _ hh => (bulk_derivative K hK hh).differentiableAt.differentiableWithinAt)
    (bulk_right_continuous K hK) self_mem_nhdsWithin (bulk_deriv_tendsto K hK)

/-- Fejér recovery stated directly as a one-sided pressure derivative. -/
theorem fejer_derivative_limit (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun n : ℕ => D (localG (Real.exp (-2*K))) n / n) atTop
      (𝓝 (derivWithin (bulk K) (Ici 0) 0)) := by
  rw [(bulk_right_derivative K hK).derivWithin (uniqueDiffWithinAt_Ici 0)]
  exact (cubes_cubicFamily K hK).stable.fejer_limit

/-- The continuity hypothesis of the compact-family theorem can be
expressed entirely in terms of the physical pressure and its right derivative. -/
theorem compactMag_derivative (u : BondParameter) :
    compactMag u = if (u:ℝ) = 0 then 1 else
      derivWithin (bulk (-Real.log u / 2)) (Ici 0) 0 := by
  unfold compactMag
  split
  · rfl
  next h =>
    have hu := lt_of_le_of_ne u.2.1 (Ne.symm h)
    have hk : 0 ≤ -Real.log u / 2 :=
      div_nonneg (neg_nonneg.mpr (Real.log_nonpos u.2.1 u.2.2)) (by norm_num)
    rw [(bulk_right_derivative _ hk).derivWithin (uniqueDiffWithinAt_Ici 0),
      show -2 * (-Real.log u / 2) = Real.log u by ring, Real.exp_log hu]

theorem uniform_fejer_derivative (hm : Continuous compactMag) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ K : ℝ, 0 ≤ K →
      |D (localG (Real.exp (-2*K))) n / n - derivWithin (bulk K) (Ici 0) 0| < ε := by
  intro ε hε
  filter_upwards [uniform_bulk_fejer hm ε hε] with n hn K hK
  rw [(bulk_right_derivative K hK).derivWithin (uniqueDiffWithinAt_Ici 0)]
  exact hn K hK

end Torus
end IsingBounds
