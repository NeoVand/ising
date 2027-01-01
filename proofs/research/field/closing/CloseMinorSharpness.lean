import CloseMinorOptimal

/-! A strictly positive symmetric matrix with two spin values attains
the constant two. This sharpness concerns the matrix inequality. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset

theorem minor_constant (C : ℝ)
    (hb : ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (s : Fin 2 → ℝ),
      (∀ x y, 0 < A x y) → (∀ x y, A x y = A y x) → (∀ x, (s x)^2 = 1) →
      (∑ x, ∑ y, s x * (A x y)^2) = 0 → 0 < Matrix.trace (A*A) →
      ((∑ x, ∑ y, s x * s y * (A x y)^2) / Matrix.trace (A*A))^2 ≤
        C * (1 - Matrix.trace ((A*A)*(A*A)) / Matrix.trace (A*A)^2)) : 2 ≤ C := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = j then 2 else 1
  let s : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1
  have ha : ∀ i j, 0 < A i j := by
    intro i j
    simp only [A,Matrix.of_apply]
    split <;> norm_num
  have he : ∀ i j, A i j = A j i := by
    intro i j
    simp only [A,Matrix.of_apply,eq_comm]
  have hs : ∀ i, (s i)^2 = 1 := by
    intro i
    unfold s
    split <;> norm_num
  have h := hb A s ha he hs (by norm_num [A,s,Fin.sum_univ_two])
    (by norm_num [A,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two])
  norm_num [A,s,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two] at h
  linarith only [h]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.minor_constant
