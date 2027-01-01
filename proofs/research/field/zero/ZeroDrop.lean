import ZeroWind
import GlueRect
import ShiftTower
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open FieldTower FieldGlue.Box WindingBand IsingBand
variable {κ h c : ℝ} {r n : ℕ}

theorem one_drop {v m E p q : ℝ} (hm : 0 < m) (hv : 0 < v) (hb : v ≤ 4*m^3)
    (he : 0 ≤ E) (hs : m^2 * E ≤ 1/8) (h₁ : 0 ≤ FieldTower.flux v p q)
    (h₂ : m * FieldTower.flux v p q ≤ v * E) : 0 ≤ p - q ∧ p - q ≤ E/m := by
  have hu : FieldTower.flux v p q ≤ 1/2 := by
    apply (mul_le_mul_iff_right₀ hm).mp
    apply h₂.trans
    apply (mul_le_mul_of_nonneg_right hb he).trans
    linarith only [mul_le_mul_of_nonneg_left hs hm.le]
  have ht := IsingTower.loss_bounds h₁ hu
  rw [invert] at ht
  constructor
  · exact nonneg_of_mul_nonneg_right (h₁.trans ht.1) (by positivity : 0 < 2*v)
  rw [le_div_iff₀ hm]
  apply (mul_le_mul_iff_right₀ hv).mp
  linarith only [h₂,mul_le_mul_of_nonneg_right ht.2 hm.le]

theorem Certificate.box_drop (C : Certificate κ c r) (hk : 0 < κ) (hh : 0 ≤ h)
    (hn : 2*(r+2) < n) (hs : (n:ℝ)^2 * exp (1 - c*n) ≤ 1/8) :
    0 ≤ base κ h n - base κ h (2*n) ∧
    base κ h n - base κ h (2*n) ≤ 3*exp (1 - c*n)/n := by
  have hn' : 3 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have hm : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht : 2*(r+2) < 2*n := by omega
  have step {p q v : ℝ} (hv : 0 < v) (hb : v ≤ 4*(n:ℝ)^3) :=
    one_drop (p:=p) (q:=q) hm hv hb (exp_pos _).le hs
  obtain ⟨l,S,D⟩ := data_exists hn' hk h (physicalGrid n)
  have h₀ := C.shifted hk.le hh hn hn (0 : Mom n)
  rw [←D.first] at h₀
  have h₁ := seam _ (fun _ => hk.le) (fun _ => hh) (FieldGlue.Box.small _ _ _)
    (C.periodic_control hk.le hh hn hn ht 0)
  have h₂ := seam _ (fun _ => hk.le) (fun _ => hh) (FieldGlue.Box.small _ _ _)
    (C.periodic_control hk.le hh hn ht ht 0)
  rw [FieldGlue.Box.first hn',FieldGlue.Box.card] at h₁
  rw [FieldGlue.Box.second hn',FieldGlue.Box.card] at h₂
  have ha := step (by positivity : 0 < (n:ℝ)^3) (by linarith [pow_pos hm 3]) h₀.1
    ((mul_le_mul_of_nonneg_left h₀.2 hm.le).trans_eq (by ring))
  have hb := step (by positivity : 0 < 2*(n:ℝ)^3) (by linarith [pow_pos hm 3]) h₁.1
    (h₁.2.trans_eq (by push_cast; ring))
  have he := step (by positivity : 0 < 4*(n:ℝ)^3) le_rfl h₂.1
    (h₂.2.trans_eq (by push_cast; ring))
  rw [mul_div_assoc]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,he.1,he.2]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.one_drop
#print axioms FieldParity.Local.Zero.Certificate.box_drop
