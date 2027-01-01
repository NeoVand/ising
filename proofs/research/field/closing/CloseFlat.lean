import ZeroFiniteGap

/-! One cube adapted to the side length gives a pressure lower bound
at the bulk axial rate for every strictly positive coupling. -/
noncomputable section
namespace FieldParity.Local.Zero
open Real FieldTower
variable {κ : ℝ} {n r : ℕ}

def flatRadius (n : ℕ) := (n-3)/4 - 1

theorem flat_scale (hn : 15 ≤ n) :
    2*(2*(flatRadius n + 1)+1) < n ∧ 3 ≤ (flatRadius n:ℝ)+1 ∧
    (n:ℝ) ≤ 4*((flatRadius n:ℝ)+1) + 6 ∧
    24*((flatRadius n:ℝ)+1)^2 + 2 ≤ 2*(n:ℝ)^2 := by
  unfold flatRadius
  have h : 4*((↑((n-3)/4 - 1:ℕ):ℝ)+1)+3 ≤ n := by
    exact_mod_cast (show 4*((n-3)/4-1+1)+3 ≤ n by omega)
  refine ⟨by omega,?_,?_,?_⟩
  · exact_mod_cast (show 3 ≤ (n-3)/4-1+1 by omega)
  · exact_mod_cast (show n ≤ 4*((n-3)/4-1+1)+6 by omega)
  · have hs := pow_le_pow_left₀ (by positivity) h 2
    nlinarith

theorem flat_width (hn : 15 ≤ n) :
    shellWidth (flatRadius n) * n ≤ 6 * log (2*(n:ℝ)^2) := by
  obtain ⟨_,hl,hu,ha⟩ := flat_scale hn
  let L := (flatRadius n:ℝ)+1
  have hd : (n:ℝ) / L ≤ 6 := (div_le_iff₀ (by unfold L; positivity)).mpr
    (by unfold L; linarith only [hl,hu])
  have hp : 0 ≤ log (24*L^2+2) := log_nonneg (by nlinarith [sq_nonneg L])
  calc
    _ = (n:ℝ) / L * log (24*L^2+2) := by unfold L shellWidth; ring
    _ ≤ 6 * log (24*L^2+2) := mul_le_mul_of_nonneg_right hd hp
    _ ≤ _ := mul_le_mul_of_nonneg_left (log_le_log (by positivity) ha) (by norm_num)

theorem pressure_from_width (hk : 0 < κ) (hr : 2*(2*(r+1)+1) < n)
    {B : ℝ} (hp : 0 < B) (hw : shellWidth r * n ≤ log B) :
    exp (-axial hk*n) / (8*(n:ℝ)^3*B) ≤ base κ 0 n - FieldTower.bulk κ 0 := by
  apply le_trans _ (pressure_floor hk hr)
  have hh : shellEstimate κ r ≤ axial hk := (shell_interval hk r).1
  rw [div_mul_eq_div_div_swap,←exp_log hp,←exp_sub]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply exp_le_exp.mpr
  linarith only [hw,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) n)]

theorem pressure_lower (hk : 0 < κ) (hn : 15 ≤ n) :
    exp (-axial hk*n) / (8*(n:ℝ)^3*(2*(n:ℝ)^2)^6) ≤
      base κ 0 n - FieldTower.bulk κ 0 := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply pressure_from_width hk (flat_scale hn).1 (by positivity)
  rw [log_pow]
  simpa only [Nat.cast_ofNat] using flat_width hn

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.flat_width
#print axioms FieldParity.Local.Zero.pressure_from_width
#print axioms FieldParity.Local.Zero.pressure_lower
