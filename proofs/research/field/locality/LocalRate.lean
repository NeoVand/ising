import LocalCubic
import WindNorm

noncomputable section
namespace FieldParity.Local
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical

theorem positive_all (f : Cubic → ℝ) (hp : ∀ j, 0 < f (axis j))
    (hn : ∀ x, f (-x) = f x) (hs : ∀ x y, f x * f y ≤ f (x+y)) (x : Cubic) :
    0 < f x := by
  have h₀ : 0 < f 0 := by
    simpa [hn] using (mul_pos (hp 0) (hp 0)).trans_le
      (show f (axis 0) * f (axis 0) ≤ f (axis 0 + -axis 0) by simpa [hn] using hs (axis 0) (-axis 0))
  have h₁ (j : Fin 3) (n : ℕ) : 0 < f (n • axis j) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [succ_nsmul]
      exact (mul_pos ih (hp j)).trans_le (hs _ _)
  have h₂ (j : Fin 3) (n : ℤ) : 0 < f (n • axis j) := by
    cases n with
    | ofNat n => exact_mod_cast h₁ j n
    | negSucc n =>
      rw [Int.negSucc_eq,neg_smul,hn]
      exact_mod_cast h₁ j (n+1)
  have he : x = x 0 • axis 0 + x 1 • axis 1 + x 2 • axis 2 := by
    ext i
    fin_cases i <;> simp [axis]
  rw [he]
  exact (mul_pos ((mul_pos (h₂ _ _) (h₂ _ _)).trans_le (hs _ _)) (h₂ _ _)).trans_le (hs _ _)

theorem global_upper {κ h : ℝ} (hk : 0 ≤ κ) (hh : 0 ≤ h) (x : Cubic) :
    C h (cubicK κ) x 0 ≤ 2 / (1 + cosh (2*h)^((taxicab x).toNat.succ)) :=
  (infinite_mixing hh (cubic_pos hk) (cubic_step κ)
    (x:=0) (y:=x) (d:=(taxicab x).toNat) (by
      simp [taxicab]
      exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))).2

theorem step_bound {κ h : ℝ} (hk : 0 ≤ κ) (hh : 0 ≤ h) (x : Cubic) :
    C h (cubicK κ) x 0 ≤ 1 := by
  apply (global_upper hk hh x).trans
  rw [div_le_iff₀ (by positivity),one_mul]
  linarith [one_le_pow₀ (one_le_cosh (2*h)) (n:=(taxicab x).toNat.succ)]

theorem taxicab_scale (x : Cubic) (n : ℕ) :
    (taxicab (n • x)).toNat = n * (taxicab x).toNat := by
  have he : taxicab (n • x) = (n:ℤ) * taxicab x := by
    simp [taxicab,abs_mul,mul_add]
  rw [he,Int.toNat_mul,Int.toNat_natCast]
  · positivity
  · unfold taxicab; positivity

end FieldParity.Local
#print axioms FieldParity.Local.positive_all
#print axioms FieldParity.Local.global_upper
#print axioms FieldParity.Local.step_bound
#print axioms FieldParity.Local.taxicab_scale
