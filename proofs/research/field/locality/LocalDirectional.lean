import LocalRate
import LocalNeighbor
import GlueBulkProduct

/-! Construct the inverse correlation length in every lattice direction
from spin sums, before making any assumptions on renewal or cyclic words. -/
noncomputable section
namespace FieldParity.Local
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h : ℝ}

def physicalCorrelation (hk : 0 < κ) (hh : 0 ≤ h) : IsingWind.Correlation Cubic where
  F x := C h (cubicK κ) x 0
  pos := positive_all _ (neighbor_positive hk hh) (bulk_neg hk.le hh) (bulk_product hk.le hh)
  bound := step_bound hk.le hh
  super := bulk_super hk.le hh

def lengthRate (hk : 0 < κ) (hh : 0 ≤ h) (x : Cubic) :=
  (physicalCorrelation hk hh).ξ x

theorem inverse_length (hk : 0 < κ) (hh : 0 ≤ h) (x : Cubic) :
    Tendsto (fun n : ℕ => -log (C h (cubicK κ) (n • x) 0) / n) atTop
      (𝓝 (lengthRate hk hh x)) :=
  (physicalCorrelation hk hh).limit x

theorem upper_from_rate (hk : 0 < κ) (hh : 0 ≤ h) (x : Cubic) :
    C h (cubicK κ) x 0 ≤ exp (-lengthRate hk hh x) := by
  let F := physicalCorrelation hk hh
  have hb : BddBelow (Set.range fun n => F.cost x n / n) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact div_nonneg (neg_nonneg.mpr (log_nonpos (F.pos _).le (F.bound _))) (Nat.cast_nonneg _)
  have ht := (F.sub x).lim_le_div hb (by decide : (1:ℕ) ≠ 0)
  change F.F x ≤ exp (-F.ξ x)
  rw [← log_le_iff_le_exp (F.pos x)]
  simp only [IsingWind.Correlation.cost,one_smul,Nat.cast_one,div_one] at ht
  change F.ξ x ≤ -log (F.F x) at ht
  linarith

theorem length_lower (hk : 0 < κ) (hh : 0 ≤ h) (x : Cubic) :
    ((taxicab x).toNat:ℝ) * log (cosh (2*h)) ≤ lengthRate hk hh x := by
  let D := ((taxicab x).toNat:ℝ) * log (cosh (2*h))
  have h0 : Tendsto (fun n : ℕ => log 2 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => D - log 2 / (n:ℝ)) atTop (𝓝 D) := by
    simpa using h0.const_sub D
  apply le_of_tendsto_of_tendsto ht (inverse_length hk hh x)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hu := global_upper hk.le hh (n • x)
  rw [taxicab_scale] at hu
  have hq : C h (cubicK κ) (n • x) 0 ≤ 2 / cosh (2*h)^(n*(taxicab x).toNat) := by
    apply hu.trans
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      ((pow_le_pow_right₀ (one_le_cosh _) (Nat.le_succ _)).trans
        (le_add_of_nonneg_left zero_le_one))
  have hp : 0 < C h (cubicK κ) (n • x) 0 := (physicalCorrelation hk hh).pos _
  have hv := log_le_log hp hq
  rw [log_div (by norm_num) (by positivity),log_pow,Nat.cast_mul] at hv
  have hr : (0:ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hr,sub_mul,div_mul_cancel₀ _ hr.ne']
  unfold D
  linarith

end FieldParity.Local
#print axioms FieldParity.Local.physicalCorrelation
#print axioms FieldParity.Local.inverse_length
#print axioms FieldParity.Local.upper_from_rate
#print axioms FieldParity.Local.length_lower
