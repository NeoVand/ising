import ShiftMass

/-! Centered representatives. At even n either tied boundary is
exponentially small. We keep the positive one. -/
noncomputable section
open Finset IsingBand TransferBridge
namespace WindingBand
variable {n : ℕ} [NeZero n]

abbrev Offset := ℤ × ℤ

def center (x : Fin n) : ℤ :=
  if 2*(x.val:ℤ) ≤ n then (x.val:ℤ) else (x.val:ℤ)-n

def representative (w : Mom n) : Offset := (center w.1,center w.2)
def residue (n : ℕ) [NeZero n] (z : Offset) : Mom n := (modFin n z.1,modFin n z.2)

def Far (n : ℕ) (z : Offset) : Prop :=
  n ≤ 2*|z.1| ∨ n ≤ 2*|z.2|

omit [NeZero n] in
theorem center_bounds (x : Fin n) : - (n:ℤ) < 2*center x ∧ 2*center x ≤ n := by
  have hh := x.isLt
  unfold center
  split <;> omega

theorem center_mod (x : Fin n) : modFin n (center x) = x := by
  have h₁ : modFin n (x.val:ℤ) = x := by
    rw [show (x.val:ℤ) = x.val • (1:ℤ) by simp,map_nsmul,mod_one]
    apply (ZMod.finEquiv n).injective
    rw [map_nsmul,map_one,nsmul_eq_mul,mul_one]
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ k => exact Fin.cast_val_eq_self x
  have h₂ : modFin n (n:ℤ) = 0 := (mod_zero _).mpr (dvd_refl _)
  unfold center
  split <;> simp [h₁,h₂]

theorem representative_mod (w : Mom n) : residue n (representative w) = w := by
  simp [representative,residue,center_mod]

theorem center_unique (x : Fin n) (z : ℤ) (hz : modFin n z = x)
    (hs : 2*|z| < n) : z = center x := by
  have hdiv : (n:ℤ) ∣ z-center x := (mod_zero _).mp (by rw [map_sub,hz,center_mod,sub_self])
  have hh := center_bounds x
  have hj := neg_le_abs z
  have hk := le_abs_self z
  by_cases h : center x ≤ z
  · exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) hdiv)
  · have hi : (n:ℤ) ∣ center x - z := by rw [← neg_sub]; exact dvd_neg.mpr hdiv
    exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) hi)).symm

theorem far_alias (w : Mom n) (z : Offset) (h : residue n z = w)
    (hne : z ≠ representative w) : Far n z := by
  by_contra h'
  unfold Far at h'
  push Not at h'
  exact hne (Prod.ext (center_unique _ _ (congrArg Prod.fst h) h'.1)
    (center_unique _ _ (congrArg Prod.snd h) h'.2))

/-- A fixed multiple of n bounds the support in both directions.
The multiple may cover both axial lengths. -/
def window (M n : ℕ) : Finset Offset :=
  let b := (M:ℤ) * n
  Icc (-b) b ×ˢ Icc (-b) b

omit [NeZero n] in
theorem window_card (M n : ℕ) :
    ((window M n).card:ℝ) = (2*(M:ℝ)*n+1)^2 := by
  simp only [window,card_product,Int.card_Icc, Nat.cast_mul]
  have he : (↑M*↑n + 1 - -(↑M*↑n):ℤ) = ((2*M*n+1:ℕ):ℤ) := by push_cast; ring
  rw [he,Int.toNat_natCast]
  push_cast
  ring

end WindingBand
#print axioms WindingBand.center_bounds
#print axioms WindingBand.center_mod
#print axioms WindingBand.representative_mod
#print axioms WindingBand.center_unique
#print axioms WindingBand.far_alias
#print axioms WindingBand.window_card
