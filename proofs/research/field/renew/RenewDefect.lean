import RenewSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-! Continue the height transform slightly past one under a mass defect. -/
noncomputable section
open Finset Real IsingBand WindingBand IsingCyclic Filter Topology
open scoped Classical
namespace FieldParity.Local.Renew
variable {p : Pole.Law} {a c m κ h : ℝ}

theorem smaller (hp : Pole.Positive p) (hm : Pole.Moment p a)
    {b : ℝ} (hb : b ≤ a) : Summable (weigh b (Pole.layer p)) := by
  apply Summable.of_nonneg_of_le _ _ hm
  · intro j
    exact mul_nonneg (Pole.layer_nonneg hp _) (exp_pos _).le
  intro j
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)))
    (Pole.layer_nonneg hp j)

theorem subcritical (hp : Pole.Positive p) (ha : 0 < a) (hm : Pole.Moment p a)
    (hs : ∑' j, Pole.layer p j < 1) (hc : 0 < c) :
    ∃ b : ℝ, 0 < b ∧ b < c ∧ Summable (weigh b (words p)) := by
  have ht : Tendsto (fun b : ℝ => ∑' j, weigh b (Pole.layer p) j) (𝓝[>] 0)
      (𝓝 (∑' j, Pole.layer p j)) := by
    apply tendsto_tsum_of_dominated_convergence
      (f := fun b j => weigh b (Pole.layer p) j) hm
    · intro j
      have ht : Continuous (fun b : ℝ => Pole.layer p j * exp (b*j)) := by fun_prop
      simpa [weigh] using (ht.continuousAt.continuousWithinAt
        (x:=0) (s:=Set.Ioi 0)).tendsto
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ha)] with b hb
    intro j
    rw [Real.norm_of_nonneg (show 0 ≤ weigh b (Pole.layer p) j from
      mul_nonneg (Pole.layer_nonneg hp _) (exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb.le (Nat.cast_nonneg _)))
      (Pole.layer_nonneg hp j)
  have hpos : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
  obtain ⟨b,hb,hb',h₁,h₂⟩ := ((ht.eventually (gt_mem_nhds hs)).and
    (hpos.and (eventually_nhdsWithin_of_eventually_nhds
      ((gt_mem_nhds ha).and (gt_mem_nhds hc))))).exists
  exact ⟨b,hb',h₂,(words_sum hp (smaller hp hm h₁.le).hasSum hb).summable⟩

theorem mass_iff (hp : Pole.Positive p) (ha : 0 < a) (hm : Pole.Moment p a)
    (hs : SubLaw p) : HasSum (Pole.massAt p) 1 ∨ ∑' j, Pole.layer p j < 1 := by
  have h : Summable (Pole.layer p) := (smaller hp hm ha.le).congr (by simp [weigh])
  have hle : ∑' j, Pole.layer p j ≤ 1 := by
    apply le_of_tendsto h.hasSum.tendsto_sum_nat
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact hs k
  rcases hle.eq_or_lt with he | hl
  · left
    have hl' (t : ℕ) : HasSum (fun u => Pole.massAt p (t,u)) (Pole.layer p t) := by
      apply hasSum_sum_of_ne_finset_zero
      intro u hu
      exact Finsupp.notMem_support_iff.mp hu
    have ht : Summable (Pole.massAt p) := (summable_prod_of_nonneg
      (show 0 ≤ Pole.massAt p from fun _ => hp.nonneg _ _)).mpr
      ⟨fun j => (hl' j).summable,h.congr fun j => (hl' j).tsum_eq.symm⟩
    apply ht.hasSum_iff.mpr
    rw [ht.tsum_prod,← he]
    exact tsum_congr fun t => (hl' t).tsum_eq
  exact Or.inr hl

end FieldParity.Local.Renew
#print axioms FieldParity.Local.Renew.subcritical
#print axioms FieldParity.Local.Renew.mass_iff
