import PoleOrigin

/-! The exponential moment in height controls the full space-height series
including its vertical derivative on a strictly larger disk. -/
noncomputable section
open IsingBand WindingBand Finset Real
open scoped Classical
namespace Pole

theorem disk_majorant {a : ℝ} (ha : 0 < a) (j : ℕ) :
    ((j:ℝ)+1) * exp (a/2)^j ≤ (1 / (a/2) + 1) * exp (a*j) := by
  let b := a/2
  have hb : 0 < b := half_pos ha
  have he := add_one_le_exp (b*j)
  have hm : (j:ℝ) ≤ 1 / b * exp (b*j) := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hb]
    linarith
  have hn : 1 ≤ exp (b*j) := one_le_exp_iff.mpr (by positivity)
  rw [← exp_nat_mul,show a * (j:ℝ) = b*j+b*j by unfold b; ring,exp_add,
    show (j:ℝ)*(a/2) = b*j by unfold b; ring,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  change (j:ℝ)+1 ≤ (1/b+1)*_
  rw [add_mul,one_mul]
  exact add_le_add hm hn

theorem disk_summable {p : Law} {a : ℝ} (hp : Positive p) (ha : 0 < a)
    (hs : Summable (fun j => (∑ u ∈ (p j).coeff.support, (p j).coeff u) * exp (a*j))) :
    Summable (fun v : ℕ × Offset => massAt p v * ((v.1:ℝ)+1) * exp (a/2)^v.1) := by
  let w := fun v : ℕ × Offset => massAt p v * exp (a*v.1)
  have hw : 0 ≤ w := fun v => mul_nonneg (hp.nonneg _ _) (exp_pos _).le
  have hf (j : ℕ) : HasSum (fun u => w (j,u))
      ((∑ u ∈ (p j).coeff.support, (p j).coeff u) * exp (a*j)) := by
    rw [sum_mul]
    apply hasSum_sum_of_ne_finset_zero
    intro u hu
    simp only [w,massAt,Finsupp.notMem_support_iff.mp hu,zero_mul]
  have ht := (summable_prod_of_nonneg hw).mpr
    ⟨fun j => (hf j).summable,hs.congr fun j => (hf j).tsum_eq.symm⟩
  apply Summable.of_nonneg_of_le _ _ (ht.mul_left (1 / (a/2) + 1))
  · intro v
    have hn : 0 ≤ massAt p v := hp.nonneg _ _
    positivity
  intro v
  unfold w
  rw [mul_assoc,mul_left_comm (1 / (a/2) + 1)]
  exact mul_le_mul_of_nonneg_left (disk_majorant ha _) (hp.nonneg _ _)

end Pole
#print axioms Pole.disk_majorant
#print axioms Pole.disk_summable
