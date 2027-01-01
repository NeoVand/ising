import IsingBounds.Limit
import IsingBounds.Tauberian
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Stabilized magnetization and its boundary limit

Positive-field magnetization is an antitone function of fugacity. This is
proved from the finite partition polynomial by symmetrizing a covariance.
It passes to the infinite-volume limit by domination of the Fejér series.
-/
noncomputable section
open Filter Topology Finset Set
namespace IsingBounds

/-- Magnetization defined by the bulk moment sequence at 0 < t < 1. -/
def bulkMag (G : ℕ → ℝ) (t : ℝ) : ℝ :=
  (1-t)^2 * ∑' j : ℕ, D G (j+1) * t^j

private theorem meanFormula (b : Box) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    (1-b.M t) * b.size / 2 =
    (∑ S, (S.card:ℝ) * (b.activity S * t^S.card)) / partition b.activity t := by
  have ht' := ht.1
  have hp := b.partition_pos ht'.le
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun S : Finset (Fin b.size) => fun x : ℝ => b.activity S * x^S.card)
    (A' := fun S => b.activity S * ((S.card:ℝ)*t^(S.card-1)))
    (fun S _ => (hasDerivAt_pow S.card t).const_mul (b.activity S))
  have e := (b.p_deriv t ht).unique ((hd.log hp.ne').div_const (b.size:ℝ))
  change (1-b.M t)/(2*t) =
    (∑ S, b.activity S * ((S.card:ℝ)*t^(S.card-1))) / partition b.activity t / b.size at e
  have hp' : 0 < (b.size:ℝ) := by exact_mod_cast b.hsize
  have heq :
      (∑ S, (S.card:ℝ) * (b.activity S * t^S.card)) =
      t * ∑ S, b.activity S * ((S.card:ℝ)*t^(S.card-1)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro S _
    by_cases hz : S.card = 0
    · simp [hz]
    rw [← pow_sub_one_mul hz]
    ring
  rw [heq]
  field_simp at e ⊢
  linarith

private theorem covariance {ι : Type} [Fintype ι] (w f g : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hfg : ∀ i j, f i ≤ f j → g i ≤ g j) :
    (∑ i, f i*w i) * (∑ i, w i*g i) ≤ (∑ i, f i*(w i*g i)) * (∑ i, w i) := by
  have h0 : 0 ≤ ∑ i, ∑ j, w i*w j*((f i-f j)*(g i-g j)) := by
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    apply mul_nonneg (mul_nonneg (hw i) (hw j))
    rcases le_total (f i) (f j) with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hfg i j h))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hfg j i h))
  have he :
      (∑ i, ∑ j, w i*w j*((f i-f j)*(g i-g j))) =
      (∑ i, f i*(w i*g i)) * (∑ i, w i) + (∑ i, w i) * (∑ i, f i*(w i*g i)) -
      (∑ i, f i*w i) * (∑ i, w i*g i) - (∑ i, w i*g i) * (∑ i, f i*w i) := by
    simp only [sum_mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [he] at h0
  linarith

theorem Box.M_antitone (b : Box) : AntitoneOn b.M (Ioo (0:ℝ) 1) := by
  intro t ht u hu htu
  have ht' := ht.1
  let w := fun S : Finset (Fin b.size) => b.activity S * t^S.card
  let f := fun S : Finset (Fin b.size) => (S.card:ℝ)
  let g := fun S : Finset (Fin b.size) => (u/t)^S.card
  have he (S : Finset (Fin b.size)) : w S*g S = b.activity S*u^S.card := by
    dsimp [w,g]
    rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ ht'.ne']
  have h := covariance w f g (fun S => mul_nonneg (b.positive _) (pow_nonneg ht'.le _))
    (fun S T h => pow_le_pow_right₀ ((one_le_div ht').mpr htu)
      (Nat.cast_le.mp h))
  simp_rw [he] at h
  have hl : (1-b.M t) * b.size / 2 ≤ (1-b.M u) * b.size / 2 := by
    rw [meanFormula b t ht, meanFormula b u hu,
      div_le_div_iff₀ (b.partition_pos ht'.le) (b.partition_pos hu.1.le)]
    exact h
  have hp : 0 < (b.size:ℝ) := by exact_mod_cast b.hsize
  have hm : 1-b.M t ≤ 1-b.M u := le_of_mul_le_mul_right (by linarith) hp
  linarith

private theorem bulkMag_tendsto {α : Type*} {l : Filter α}
    (G : α → ℕ → ℝ) (F : ℕ → ℝ) (bd : ∀ x j, 0 ≤ D (G x) j ∧ D (G x) j ≤ 2*j)
    (h : ∀ j, Tendsto (fun x => D (G x) j) l (𝓝 (D F j)))
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun x => bulkMag (G x) t) l (𝓝 (bulkMag F t)) := by
  have hs := ((Taub.first_moment ht.1.le ht.2).summable.add
    (summable_geometric_of_lt_one ht.1.le ht.2)).mul_left 2
  apply Tendsto.const_mul
  apply tendsto_tsum_of_dominated_convergence hs (fun j => (h (j+1)).mul_const (t^j))
  filter_upwards with x j
  have h0 := ht.1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (bd _ _).1 (pow_nonneg h0.le _))]
  calc
    _ ≤ 2*((j+1:ℕ):ℝ) * t^j := mul_le_mul_of_nonneg_right (bd x _).2 (pow_nonneg h0.le _)
    _ = _ := by push_cast; ring

namespace Stable
variable {b : ℕ → Box} {G : ℕ → ℝ} (h : Stable b G)
include h

theorem Dsqrt (j k : ℕ) :
    |Real.sqrt (D G (j+k)) - Real.sqrt (D G j)| ≤ Real.sqrt (2*(k:ℝ)) := by
  obtain ⟨L,hL⟩ := (h.stablePrefix (j+k)).exists
  rw [← D_congr hL, ← D_congr (G := (b L).G) (H := G) (n := j)
    (fun i hi => hL i (by omega))]
  exact D_sqrt_continuity (b L).w (b L).angle (b L).w_nonneg
    (b L).w_sum (b L).M_le_one j k

theorem magLimit {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun L => (b L).M t) atTop (𝓝 (bulkMag G t)) := by
  have hD (j : ℕ) : Tendsto (fun L => D (b L).G j) atTop (𝓝 (D G j)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [h.stablePrefix j] with L hL
    exact (D_congr hL).symm
  apply (bulkMag_tendsto (fun L => (b L).G) G (fun L => (b L).bounds) hD ht).congr'
  exact Eventually.of_forall fun L => D_mag (b L).w (b L).angle (b L).w_sum ht.1.le ht.2

theorem magAntitone : AntitoneOn (bulkMag G) (Ioo (0:ℝ) 1) := by
  intro t ht u hu htu
  exact le_of_tendsto_of_tendsto (h.magLimit hu) (h.magLimit ht)
    (Eventually.of_forall fun L => (b L).M_antitone ht hu htu)

theorem magBounds {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    bulkMag G t ∈ Icc (0:ℝ) 1 := by
  constructor
  · apply mul_nonneg (sq_nonneg _)
    exact tsum_nonneg (fun n => mul_nonneg (h.bounds _).1 (pow_nonneg ht.1.le _))
  · exact le_of_tendsto (h.magLimit ht)
      (Eventually.of_forall fun L => (b L).M_le_one _ ht.1.le ht.2)

end Stable

/-- The right-field bulk limit, equivalently the infimum over interior
fugacities by monotonicity. -/
def spontaneous (G : ℕ → ℝ) : ℝ := ⨅ t : Ioo (0:ℝ) 1, bulkMag G t

namespace Stable
variable {b : ℕ → Box} {G : ℕ → ℝ} (h : Stable b G)
include h

theorem mag_boundary :
    Tendsto (bulkMag G) (𝓝[<] 1) (𝓝 (spontaneous G)) := by
  apply (tendsto_comp_coe_Ioo_atTop (show (0:ℝ) < 1 by norm_num)).mp
  apply tendsto_atTop_ciInf
  · exact fun x y hxy => h.magAntitone x.2 y.2 hxy
  · refine ⟨0, ?_⟩
    rintro _ ⟨t,rfl⟩
    exact (h.magBounds t.2).1

theorem spontaneous_bounds : spontaneous G ∈ Icc (0:ℝ) 1 := by
  apply isClosed_Icc.mem_of_tendsto h.mag_boundary
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
  exact h.magBounds ht

theorem fejer_limit :
    Tendsto (fun n : ℕ => D G n / n) atTop (𝓝 (spontaneous G)) :=
  abel_to_fejer G (spontaneous G) h.bounds h.Dsqrt h.mag_boundary

end Stable

section Families
variable {α : Type*} {b : α → ℕ → Box} {G : α → ℕ → ℝ}
    (hs : ∀ x, Stable (b x) (G x))
include hs

theorem uniform_of_abel (hab : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[<] 1, ∀ x,
    |bulkMag (G x) t - spontaneous (G x)| < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x, |D (G x) n / n - spontaneous (G x)| < ε :=
  abel_to_fejer_uniform G (fun x => spontaneous (G x)) zero_le_one
    (fun x => by
      have hx := (hs x).spontaneous_bounds
      rw [abs_of_nonneg hx.1]
      exact hx.2)
    (fun x => (hs x).bounds) (fun x => (hs x).Dsqrt) hab

variable [TopologicalSpace α]
    (hg : ∀ j, Continuous (fun x => G x j))
include hg

theorem bulkMag_continuous {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Continuous (fun x => bulkMag (G x) t) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply bulkMag_tendsto G (G x) (fun y => (hs y).bounds) _ ht
  intro j
  have hd : Continuous (fun y => D (G y) j) := by
    unfold D
    fun_prop
  exact hd.continuousAt.tendsto

variable [CompactSpace α] (hm : Continuous (fun x => spontaneous (G x)))
include hm

/-- Dini's argument needs only continuity of the individual coefficients
and continuity of the spontaneous magnetization on the compact parameter space. -/
theorem uniform_magnetization :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[<] 1, ∀ x,
      |bulkMag (G x) t - spontaneous (G x)| < ε := by
  let F (t : Ioo (0:ℝ) 1) (x : α) := bulkMag (G x) t
  have ha : Antitone F := fun s t hst x => (hs x).magAntitone s.2 t.2 hst
  have hu := ha.tendstoUniformly_of_forall_tendsto
    (fun t => bulkMag_continuous hs hg t.2) hm (fun x =>
      (tendsto_comp_coe_Ioo_atTop (show (0:ℝ) < 1 by norm_num)).mpr (hs x).mag_boundary)
  intro ε hε
  rw [← map_coe_Ioo_atTop (show (0:ℝ) < 1 by norm_num), eventually_map]
  filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with t ht x
  have hx := ht x
  rwa [dist_comm, Real.dist_eq] at hx

theorem uniform_fejer :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x,
      |D (G x) n / n - spontaneous (G x)| < ε :=
  uniform_of_abel hs (uniform_magnetization hs hg hm)

end Families
end IsingBounds
