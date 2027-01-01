import PinChart
import PinScaling

/-!
Actual local spin hypotheses of the winding theorem for every finite-index
period subgroup. All rates and bulk covariances refer to the plus gas.
-/
open IsingCover IsingCover.Periodic Finset IsingWind IsingWind.Flat BulkBridge
  IsingCost IsingTower Filter
open scoped Classical
noncomputable section
namespace HardPin

variable {A T H : Type*} [NormedAddCommGroup A] [MetricSpace T] [AddCommGroup H]
  {Λ : AddSubgroup A} {D : Deck Λ T H} {Γ : ℕ → AddSubgroup Cubic}
  [∀ n, Fintype (Cubic ⧸ Γ n)] [∀ n, DecidableEq (Cubic ⧸ Γ n)]
  {M : Mesh D Γ basis} {k p h V : ℝ}
  (hp : Spin.Regime p (Spin.bond k) (Spin.activity k h))

theorem local_estimates (hs : Scaling M (physical hp).bulk V) (hh : 0 ≤ h) :
    LocalSpin M (fun _ => k) h (physical hp).bulk := by
  have hk : 0 < k := by
    have hpos := hp.interaction
    rw [Spin.bond,sub_pos,Real.one_lt_exp_iff] at hpos
    linarith
  refine ⟨fun _ => hk.le, hh, pinned_scaling hs (Fintype.card_fin _) basis_ne hp, ?_⟩
  let L := 1 + ∑ j, |(physical hp).bulk.ξ (basis j)|
  let t := D.m/8/L
  let b := Real.log 2 * t
  have hm := D.pos
  have hL : 0 < L := by unfold L; positivity
  have ht : 0 < t := by unfold t; positivity
  have hb : 0 < b := mul_pos (Real.log_pos (by norm_num)) ht
  refine ⟨D.m/8,by positivity,b/2,half_pos hb,?_⟩
  filter_upwards [hs.faithful,hs.norm,absorb (C:=32) (show b/2 < b by linarith) 0,
    (tendsto_const_div_atTop_nhds_zero_nat L).eventually (gt_mem_nhds hm),
    eventually_gt_atTop (0:ℕ)] with n hf hn ha hd hn'
  intro w hw
  have hl (j : Fin 3) : ‖M.ι n (basis j)‖ ≤ L/(n:ℝ) := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<n),hn]
    have hu := single_le_sum (f:=fun i => |(physical hp).bulk.ξ (basis i)|)
      (fun i _ => abs_nonneg _) (mem_univ j)
    unfold L
    linarith [le_abs_self ((physical hp).bulk.ξ (basis j))]
  have hq : (⌊t*(n:ℝ)⌋₊:ℝ)*(L/(n:ℝ)) ≤ D.m/8 := by
    apply (mul_le_mul_of_nonneg_right (Nat.floor_le (show 0 ≤ t*(n:ℝ) by positivity))
      (show 0 ≤ L/(n:ℝ) by positivity)).trans
    unfold t
    exact le_of_eq (by field_simp)
  refine (chart_compare hf hm hl hd hp _ hq w hw).trans ?_
  rw [pow_zero,mul_one] at ha
  unfold b at ha ⊢
  linarith [half_pow t n]

variable (Δ : AddSubgroup Cubic) [Δ.FiniteIndex]
  [∀ n, Fintype (Cubic ⧸ family Δ n)] [∀ n, DecidableEq (Cubic ⧸ family Δ n)]

theorem local_spin (hh : 0 ≤ h) (c : Character (periods hp Δ)) :
    LocalSpin (mesh (embedding hp Δ) (cell hp Δ) c basis) (fun _ => k) h
      (physical hp).bulk := by
  have hv : 0 < Δ.index := Nat.pos_of_ne_zero AddSubgroup.FiniteIndex.index_ne_zero
  exact local_estimates hp (scaling _ _ _ (physical_metric hp Δ)
    (by exact_mod_cast hv : 0 < (Δ.index:ℝ)) counts) hh

theorem odd (hh : 0 ≤ h) (c : Character (periods hp Δ)) :
    ∃ v, Refinement (physical hp).bulk basis (fun _ => k) h Δ
      (IsingWind.Flat.next (embedding hp Δ) c) v :=
  BulkBridge.odd hp Δ c (local_spin hp Δ hh c)

end HardPin
#print axioms HardPin.local_estimates
#print axioms HardPin.local_spin
#print axioms HardPin.odd

