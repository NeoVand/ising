import RenewDropSeam

/-! Zero-field cubic pressure. The shell test and the opposite-plane
estimate apply to all three rectangular intermediate boxes. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}
open FieldTower FieldGlue.Box WindingBand IsingBand
variable {a : ℝ} {t n m r : ℕ}

theorem box_fast (hk : 0 < κ) (hb : 0 ≤ b) (hf : fast κ b r)
    (hn : 2*(r+2) < n) (hs : (n:ℝ)^2 * exp (1-a*n) ≤ 1/8)
    (hu : 4*exp (b*(2*r+5)) * (n:ℝ)^2 * exp (-b*n) ≤ exp (-a*n)) :
    0 ≤ base κ 0 n - base κ 0 (2*n) ∧
    base κ 0 n - base κ 0 (2*n) ≤ 3*exp (1 - a*n)/n := by
  have hn' : 3 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have hm : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht : 2*(r+2) < 2*n := by omega
  have step {p q v : ℝ} (hv : 0 < v) (h : v ≤ 4*(n:ℝ)^3) :=
    one_drop (p:=p) (q:=q) hm hv h (exp_pos _).le hs
  obtain ⟨l,S,D⟩ := data_exists hn' hk 0 (physicalGrid n)
  have h₀ := seam_fast hk.le hb hf hn hn hn (by nlinarith) hu (0 : Mom n)
  rw [square_deficit hn',←D.first] at h₀
  have h₁ := seam_fast hk.le hb hf hn hn ht (by push_cast; nlinarith) hu 0
  have h₂ := seam_fast hk.le hb hf hn ht ht (by push_cast; nlinarith) hu 0
  rw [FieldGlue.Box.first hn'] at h₁
  rw [FieldGlue.Box.second hn'] at h₂
  have ha := step (by positivity : 0 < (n:ℝ)^3) (by linarith [pow_pos hm 3]) h₀.1
    (h₀.2.trans_eq (by ring))
  have hc := step (by positivity : 0 < 2*(n:ℝ)^3) (by linarith [pow_pos hm 3]) h₁.1
    (h₁.2.trans_eq (by push_cast; ring))
  have he := step (by positivity : 0 < 4*(n:ℝ)^3) le_rfl h₂.1
    (h₂.2.trans_eq (by push_cast; ring))
  rw [mul_div_assoc]
  constructor <;> linarith only [ha.1,ha.2,hc.1,hc.2,he.1,he.2]

theorem pressure_fast (hk : 0 < κ) (ha : 0 < a)
    (hm : a < lengthRate hk (le_refl 0) (axis 0)) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ FieldTower.base κ 0 n - FieldTower.bulk κ 0 ∧
      FieldTower.base κ 0 n - FieldTower.bulk κ 0 ≤ 6 * exp (1 - a*n) / n := by
  obtain ⟨b,hb,hb'⟩ := exists_between hm
  obtain ⟨r,hr⟩ := (sharp_pass hk hb').exists
  obtain ⟨N,hN⟩ := eventually_atTop.1 (IsingTower.absorb (C:=4*exp (b*(2*(r:ℝ)+5))) hb 2)
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (2*(r+2)),pressure_small ha]
    with n hn ht hs
  exact pressure_bound ha (by omega) hs fun m hl =>
    fun hu => box_fast hk (ha.trans hb).le hr (ht.trans_le hl) hu (hN m (hn.trans hl))

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.box_fast
#print axioms FieldParity.Local.Zero.pressure_fast
