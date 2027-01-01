import ZeroHeadline
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open FieldTower FieldGlue.Box WindingBand IsingBand IsingTower
open TilePressure (axis)
variable {κ h a b d : ℝ} {n : ℕ}

def rectangle (κ h a : ℝ) (n : ℕ) :=
  ∀ [NeZero n] {p q : ℕ} [NeZero p] [NeZero q],
    n ≤ p → p ≤ 2*n → n ≤ q → q ≤ 2*n →
    let G := lattice n (0:Plane p q) κ h
    let Q := 1 - G.coverZ (FieldGlue.Box.cut n p q) / G.Z^2
    0 ≤ Q ∧ (n:ℝ)*Q ≤ n*((p:ℝ)*q)*exp (1-a*n)

theorem rectangle_step (hk : 0 < κ) (hn : 3 ≤ n) (H : rectangle κ h a n)
    (hs : (n:ℝ)^2 * exp (1-a*n) ≤ 1/8) :
    0 ≤ base κ h n - base κ h (2*n) ∧
    base κ h n - base κ h (2*n) ≤ 3*exp (1-a*n)/n := by
  have hn' : 3 ≤ n := hn
  have : NeZero n := ⟨by omega⟩
  have hm : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have step {p q v : ℝ} (hv : 0 < v) (h : v ≤ 4*(n:ℝ)^3) :=
    one_drop (p:=p) (q:=q) hm hv h (exp_pos _).le hs
  obtain ⟨l,S,D⟩ := data_exists hn' hk h (physicalGrid n)
  have h₀ := H (show n ≤ n by omega) (by omega) (show n ≤ n by omega) (by omega)
  dsimp only at h₀
  rw [square_deficit hn',←D.first] at h₀
  have h₁ := H (show n ≤ n by omega) (by omega) (show n ≤ 2*n by omega) le_rfl
  have h₂ := H (show n ≤ 2*n by omega) le_rfl (show n ≤ 2*n by omega) le_rfl
  dsimp only at h₁ h₂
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

theorem pressure_of_rectangle (hk : 0 < κ) (ha : 0 < a)
    (H : ∀ᶠ n in atTop, rectangle κ h a n) :
    ∀ᶠ n in atTop, base κ h n - FieldTower.bulk κ h ≤ 6 * exp (1 - a*n) / n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 H
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (3:ℕ),pressure_small ha]
    with n hn ht hs
  exact (pressure_bound ha (by omega) hs fun m hl =>
    rectangle_step hk (ht.trans hl) (hN m (hn.trans hl))).2

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.rectangle_step
#print axioms FieldParity.Local.Zero.pressure_of_rectangle
