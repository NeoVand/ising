import ZeroRectangle
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open FieldTower FieldGlue.Box WindingBand IsingBand IsingTower
open TilePressure (axis)
variable {κ h a b d : ℝ} {n : ℕ}

theorem field_first (hk : 0 < κ) (hh : 0 ≤ h) (hn : 3 ≤ n) :
    FieldTower.bulk κ h ≤ FieldTower.first κ h n ∧ FieldTower.first κ h n ≤ base κ h n := by
  have : NeZero n := ⟨by omega⟩
  have h₁ := nonnegative_seam (lattice n (0:Plane n (2*n)) κ h)
    (FieldGlue.Box.cut n n (2*n)) (fun _ => hk.le) (fun _ => hh)
  have h₂ := nonnegative_seam (lattice n (0:Plane (2*n) (2*n)) κ h)
    (FieldGlue.Box.cut n (2*n) (2*n)) (fun _ => hk.le) (fun _ => hh)
  rw [FieldGlue.Box.first hn] at h₁
  rw [FieldGlue.Box.second hn] at h₂
  have h₀ := nonnegative_seam (lattice n (0:Mom n) κ h)
    (FieldGlue.Box.cut n n n) (fun _ => hk.le) (fun _ => hh)
  obtain ⟨l,S,D⟩ := data_exists hn hk h (physicalGrid n)
  rw [square_deficit hn,←D.first] at h₀
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact ⟨(sub_nonneg.mp (pressure_surface hk hh (show 3 ≤ 2*n by omega)).1).trans
    ((down (by positivity) h₂).trans (down (by positivity) h₁)),down (by positivity) h₀⟩

theorem field_cost [NeZero n] (hk : 0 < κ) (hh : 0 ≤ h) (hn : 3 ≤ n)
    {l : ℝ} {e : Grid n} {S : Spectrum n} (D : Data κ h e l S)
    (i : S.Mode) (hi : i ∈ S.modes) :
    S.val i ^ n ≤ 8*(n:ℝ)^3*(base κ h n - FieldTower.bulk κ h) := by
  have hw := mode_cost D i hi n
  rw [←D.first,FieldTower.flux] at hw
  have ht := add_one_le_exp (-(2*(n:ℝ)^3*(base κ h n - FieldTower.first κ h n)))
  linarith only [ht,hw,mul_le_mul_of_nonneg_left (field_first hk hh hn).1
    (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3)]

def obstructs (κ h d : ℝ) :=
  ∀ b > d, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {e : Grid n} {l : ℝ} {S : Spectrum n},
    Data κ h e l S → ∃ i ∈ S.modes, exp (-b) < S.val i

theorem field_lower (hk : 0 < κ) (hh : 0 ≤ h) (ho : obstructs κ h d)
    (hb : d < b) :
    ∀ᶠ n in atTop, scale b n ≤ base κ h n - FieldTower.bulk κ h := by
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  filter_upwards [ho c hc,absorb (C:=8) hc' 3,eventually_ge_atTop (3:ℕ)] with n H hl hn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨p,U,J⟩ := data_exists hn hk h (physicalGrid n)
  obtain ⟨i,hi,hs⟩ := H J
  have hx : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 8*(n:ℝ)^3)).mp
  apply hl.trans
  rw [scale,mul_comm,exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le hs.le _).trans (field_cost hk hh hn J i hi)

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.field_first
#print axioms FieldParity.Local.Zero.field_cost
#print axioms FieldParity.Local.Zero.field_lower
