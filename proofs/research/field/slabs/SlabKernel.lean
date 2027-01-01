import LocalDelete
import ConeProfile

/-! Slab estimates for the physical cubic lattice. -/
noncomputable section
namespace FieldParity.Local.Slabs
open IsingCover Finset Real Filter Topology
open scoped Classical
variable {κ h : ℝ}

def α (h : ℝ) := log (cosh (2*h))

theorem α_pos (hh : 0 < h) : 0 < α h :=
  log_pos (one_lt_cosh.mpr (by positivity))

theorem α_nn (h : ℝ) : 0 ≤ α h := log_nonneg (one_le_cosh _)

def K (h : ℝ) (s i : ℤ) := ConeMass.kernel (α h) (i-s)

theorem Kpos (h : ℝ) (s i : ℤ) : 0 < K h s i := exp_pos _

theorem kernel_cost (h : ℝ) {a b s : ℤ} (ha : a ≤ s) (hb : s < b) :
    cost h (b-a-2).toNat ≤
      (4 * exp (α h)) * K h s b * K h s a := by
  let n := (b-a-2).toNat
  have ht := cosh_pos (2*h)
  refine (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4)
    (pow_pos ht (n+1)) (le_add_of_nonneg_left zero_le_one)).trans ?_
  rw [div_eq_mul_inv,←exp_log (pow_pos ht _),←exp_neg,log_pow]
  unfold K ConeMass.kernel
  rw [mul_assoc,mul_assoc,←exp_add,←exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  have ht₁ : (a:ℝ) ≤ s := by exact_mod_cast ha
  have ht₂ : (s:ℝ) ≤ b := by exact_mod_cast hb.le
  rw [Int.cast_sub,Int.cast_sub,abs_of_nonneg (sub_nonneg.mpr ht₂),
    abs_of_nonpos (sub_nonpos.mpr ht₁)]
  have hs : (b:ℝ) - a - 2 ≤ (n:ℝ) := by exact_mod_cast (Int.self_le_toNat (b-a-2))
  push_cast
  unfold α
  linarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ log (cosh (2*h)) from α_nn h)]

end FieldParity.Local.Slabs
#print axioms FieldParity.Local.Slabs.kernel_cost
