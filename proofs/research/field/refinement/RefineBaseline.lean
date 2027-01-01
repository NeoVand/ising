import MomentWidth

/-! Two unshifted pressures. The second estimate from the dyadic tower
already cancels the common leading term. -/
noncomputable section
open Filter Real Spin IsingBand IsingTower
namespace FieldTower

def twoBox (κ h : ℝ) (n : ℕ) := 3*first κ h n - 2*base κ h n

theorem twoBox_from_rings {κ h a b : ℝ} {F : ℕ → ℝ}
    (ha : 0 < a) (hb : b < 2*a) (H : Rings κ h a b F) :
    ∀ᶠ n : ℕ in atTop, |twoBox κ h n - bulk κ h| ≤ 9*rate b n/(n:ℝ)^3 := by
  filter_upwards [normalized ha hb (converges κ h) H, eventually_gt_atTop 0] with n hn hp
  have hpos : 0 < (n:ℝ)^3 := by positivity
  have hmul : (n:ℝ)^3*(twoBox κ h n - bulk κ h) =
      (n:ℝ)^3*(base κ h n-bulk κ h) - 3*((n:ℝ)^3*(base κ h n-first κ h n)) := by
    unfold twoBox
    ring
  rw [le_div_iff₀ hpos,mul_comm,← abs_of_pos hpos,← abs_mul,hmul]
  exact hn.2

end FieldTower
namespace WindingBand
variable {κ h m b : ℝ} {E : Grids} {L : ∀ n, Mom n → ℝ}

theorem twoBox_eq {n : ℕ} [NeZero n] {e : Grid n} {lam : ℝ} {S : Spectrum n}
    (H : Data κ h e lam S) :
    FieldTower.twoBox κ h n = FieldTower.base κ h n +
      3/(2*(n:ℝ)^3)*log (1-deficit κ h n (0:Mom n)) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [← H.first,FieldTower.flux,sub_sub_cancel,log_exp,FieldTower.twoBox]
  field_simp
  ring

theorem twoBox_from_deficits (hκ : 0 < κ) (hmb : m < b) (hb : b < 2*m)
    (B : Input κ h m b E L) :
    ∀ᶠ n : ℕ in atTop, |FieldTower.twoBox κ h n - FieldTower.bulk κ h| ≤
      9*rate b n/(n:ℝ)^3 := by
  obtain ⟨s,l,H⟩ := families hκ h E
  let a := (m+b/2)/2
  have ha : 0 < a := by unfold a; linarith
  have ham : a < m := by unfold a; linarith
  have hb' : b < 2*a := by unfold a; linarith
  exact FieldTower.twoBox_from_rings ha hb' (derived ha ham hmb hb' B H).1

end WindingBand
#print axioms FieldTower.twoBox_from_rings
#print axioms WindingBand.twoBox_eq
#print axioms WindingBand.twoBox_from_deficits

