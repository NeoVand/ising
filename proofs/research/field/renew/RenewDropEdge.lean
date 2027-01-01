import RenewDropShell

/-! The endpoint exponential, with an explicit polynomial, for a single doubling. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}
open FieldTower FieldGlue.Box WindingBand IsingBand
variable {a : ℝ} {t n m r : ℕ}

def shellCost (κ : ℝ) (r n : ℕ) :=
  4 * (n:ℝ)^2 * (∑ z ∈ shell r, test κ r z)^2

theorem box_shell (hk : 0 < κ)
    (hn : 2*(r+2) < n) (hs : (n:ℝ)^2 * shellCost κ r n ≤ 1/8) :
    0 ≤ base κ 0 n - base κ 0 (2*n) ∧
    base κ 0 n - base κ 0 (2*n) ≤ 3*shellCost κ r n/n := by
  have hn' : 3 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have hm : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht : 2*(r+2) < 2*n := by omega
  have step {p q v : ℝ} (hv : 0 < v) (h : v ≤ 4*(n:ℝ)^3) :=
    one_drop (p:=p) (q:=q) hm hv h (by unfold shellCost; positivity : 0 ≤ shellCost κ r n) hs
  obtain ⟨l,S,D⟩ := data_exists hn' hk 0 (physicalGrid n)
  have h₀ := seam_shell hk hn hn hn (by nlinarith) (0 : Mom n)
  rw [square_deficit hn',←D.first] at h₀
  have h₁ := seam_shell hk hn hn ht (by push_cast; nlinarith) 0
  have h₂ := seam_shell hk hn ht ht (by push_cast; nlinarith) 0
  rw [FieldGlue.Box.first hn'] at h₁
  rw [FieldGlue.Box.second hn'] at h₂
  have ha := step (by positivity : 0 < (n:ℝ)^3) (by linarith [pow_pos hm 3]) h₀.1
    (h₀.2.trans_eq (by unfold shellCost; ring))
  have hc := step (by positivity : 0 < 2*(n:ℝ)^3) (by linarith [pow_pos hm 3]) h₁.1
    (h₁.2.trans_eq (by unfold shellCost; push_cast; ring))
  have he := step (by positivity : 0 < 4*(n:ℝ)^3) le_rfl h₂.1
    (h₂.2.trans_eq (by unfold shellCost; push_cast; ring))
  rw [mul_div_assoc]
  constructor <;> linarith only [ha.1,ha.2,hc.1,hc.2,he.1,he.2]


def seamEnvelope (d : ℝ) (n : ℕ) := 196 * exp (4*d) * (n:ℝ)^6 * exp (-d*n)

theorem edge_cost (hk : 0 < κ) (hn : 5 ≤ n) :
    shellCost κ ((n-1)/2-2) n ≤ seamEnvelope (lengthRate hk (le_refl 0) (axis 0)) n := by
  let d := lengthRate hk (le_refl 0) (axis 0)
  have hd : 0 ≤ d := by simpa [d] using length_lower hk (le_refl 0) (axis 0)
  let r := (n-1)/2-2
  have hl : (n:ℝ) ≤ 2*((r:ℝ)+1)+4 := by exact_mod_cast (show n ≤ 2*(r+1)+4 by unfold r; omega)
  have hu : 2*((r:ℝ)+1) ≤ n := by exact_mod_cast (show 2*(r+1) ≤ n by unfold r; omega)
  have hp : 5 ≤ (n:ℝ) := by exact_mod_cast hn
  have hq : 24*((r:ℝ)+1)^2+2 ≤ 7*(n:ℝ)^2 := by
    nlinarith [sq_le_sq₀ (by positivity) (by positivity) |>.mpr hu]
  have hs := (sharp_area hk r).trans (mul_le_mul_of_nonneg_right hq (exp_pos _).le)
  unfold shellCost seamEnvelope
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (shell_positive hk r).le hs 2)
    (by positivity : 0 ≤ 4*(n:ℝ)^2)).trans
  calc
    _ = 196*(n:ℝ)^6 * exp (-d*((r:ℝ)+1) + -d*((r:ℝ)+1)) := by
      rw [exp_add]
      unfold d
      ring
    _ ≤ 196*(n:ℝ)^6 * exp (4*d + -d*n) := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hl hd])) (by positivity)
    _ = _ := by rw [exp_add]; unfold d; ring

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.box_shell
#print axioms FieldParity.Local.Zero.edge_cost
