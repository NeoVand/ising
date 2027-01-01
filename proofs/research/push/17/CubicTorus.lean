import PhysicalCell

open IsingWind IsingWind.Flat Spin Finset Real Filter IsingCost IsingCover.Periodic
open scoped Topology Classical
noncomputable section
namespace BulkBridge

variable {p u z : ℝ} (hr : Regime p u z)

theorem residual (x : Vec) (hx : ∀ i, |x i| ≤ 1) :
    stable hr x ≤ 3*factor p u z := by
  have ht := (tendsto_const_div_atTop_nhds_zero_nat (3*factor p u z)).const_add (3*factor p u z)
  rw [add_zero] at ht
  apply le_of_tendsto_of_tendsto (stable_limit hr x) ht
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hm : (length₁ (down (scale x n)) : ℝ) ≤ 3*(n+1:ℝ) := by
    apply length_bound
    intro i
    have he : |(n:ℝ) * x i| ≤ n := by
      rw [abs_mul,Nat.abs_cast]
      exact mul_le_of_le_one_right (by positivity) (hx i)
    simp only [down,scale,Pi.smul_apply,smul_eq_mul]
    rw [abs_le] at he ⊢
    constructor <;> linarith [Int.floor_le ((n:ℝ)*x i),Int.lt_floor_add_one ((n:ℝ)*x i)]
  apply (div_le_div_of_nonneg_right ((comparison hr _).2.trans
    (mul_le_mul_of_nonneg_right hm (factor_pos hr).le)) (Nat.cast_nonneg n)).trans
  unfold factor
  apply le_of_eq
  field_simp
  ring

theorem piece (x : Ambient hr) :
    ∃ v, ‖x-point hr v‖ ≤ 3*factor p u z := by
  let y : Vec := x
  refine ⟨down y,residual hr (y - lift (down y)) ?_⟩
  intro i
  change |y i - (⌊y i⌋:ℝ)| ≤ 1
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (y i),Int.lt_floor_add_one (y i)]

variable (Δ : AddSubgroup Cubic) [Δ.FiniteIndex]

theorem covering (x : Ambient hr) :
    ∃ y ∈ periods hr Δ, ‖x-y‖ ≤ Δ.index * (3*factor p u z) := by
  let a : ℝ := Δ.index
  have ha : 0 < a := by
    have ht : 0 < Δ.index := Nat.pos_of_ne_zero AddSubgroup.FiniteIndex.index_ne_zero
    unfold a
    exact_mod_cast ht
  obtain ⟨v,hv⟩ := piece hr (a⁻¹ • x)
  refine ⟨point hr (Δ.index • v), AddSubgroup.mem_map.mpr
    ⟨_,Δ.nsmul_index_mem v,rfl⟩,?_⟩
  have h := mul_le_mul_of_nonneg_left hv ha.le
  rw [← Real.norm_of_nonneg ha.le,← norm_smul,Real.norm_of_nonneg ha.le,smul_sub,smul_inv_smul₀ ha.ne'] at h
  rw [map_nsmul,← Nat.cast_smul_eq_nsmul ℝ Δ.index]
  exact h

instance compact : CompactSpace (Ambient hr ⧸ periods hr Δ) := by
  let P := QuotientAddGroup.mk' (periods hr Δ)
  have hc : Continuous P := by
    apply LipschitzWith.continuous (K:=1)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm,← map_sub,NNReal.coe_one,one_mul]
    exact QuotientAddGroup.norm_mk_le_norm
  have hh := (isCompact_closedBall (0:Ambient hr) (Δ.index * (3*factor p u z))).image hc
  have he : P '' Metric.closedBall (0:Ambient hr) (Δ.index * (3*factor p u z)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro a
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (periods hr Δ) a
    obtain ⟨y,hy,hz⟩ := covering hr Δ x
    refine ⟨x-y, by simpa [Metric.mem_closedBall] using hz, ?_⟩
    have he : P y = 0 := (QuotientAddGroup.eq_zero_iff y).mpr hy
    rw [map_sub,he,sub_zero]
  exact ⟨he ▸ hh⟩

theorem odd {J : Type} [Fintype J] {d : J → Cubic} {K : J → ℝ} {h : ℝ}
    [∀ n, Fintype (Cubic ⧸ family Δ n)] [∀ n, DecidableEq (Cubic ⧸ family Δ n)]
    (c : Character (periods hr Δ))
    (hi : LocalSpin (mesh (embedding hr Δ) (cell hr Δ) c d) K h (physical hr).bulk) :
    ∃ v, Refinement (physical hr).bulk d K h Δ (next (embedding hr Δ) c) v :=
  refine_exists _ _ _ (physical_metric hr Δ) hi

end BulkBridge

#print axioms BulkBridge.residual
#print axioms BulkBridge.piece
#print axioms BulkBridge.covering
#print axioms BulkBridge.compact
#print axioms BulkBridge.odd
