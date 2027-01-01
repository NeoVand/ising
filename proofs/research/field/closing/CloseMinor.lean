import CloseMinorReplica

/-! Zero-field spin insertion and purity of a symmetric transfer matrix.
The vanishing first moment is used on only one crossed replica. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset

variable {V : Type} [Fintype V]

theorem minor_sharp (A : Matrix V V ℝ) (ha : ∀ x y, A x y = A y x)
    (s : V → ℝ) (hs : ∀ x, (s x)^2 = 1)
    (hz : (∑ x, ∑ y, s x * (A x y)^2) = 0) (hp : 0 < Matrix.trace (A*A)) :
    ((∑ x, ∑ y, s x * s y * (A x y)^2) / Matrix.trace (A*A))^2 ≤
      4 * (1 - (Matrix.trace ((A*A)*(A*A)) / Matrix.trace (A*A)^2)^2) := by
  let u := fun z : (V × V) × V × V => A z.1.1 z.2.1 * A z.1.2 z.2.2
  let v := fun z : (V × V) × V × V => A z.1.1 z.2.2 * A z.1.2 z.2.1
  let w := fun z : (V × V) × V × V => s z.1.1 * s z.2.1
  let b := fun x y => (A x y)^2
  have hb : ∑ x, ∑ y, b x y = Matrix.trace (A*A) := replica_square A ha
  apply replica_normalize hp
  refine replica_cauchy u v w ?_ ?_ ?_ (replica_trace A ha) ?_ ?_
  · intro z
    simp only [w,mul_pow,hs,one_mul]
  · simp only [u,mul_pow]
    exact (replica_product b b).trans (by rw [hb,sq])
  · simp only [v,mul_pow]
    exact (replica_cross b b).trans (by rw [hb,sq])
  · calc
      _ = ∑ z : (V × V) × V × V,
          (s z.1.1 * s z.2.1 * b z.1.1 z.2.1) * b z.1.2 z.2.2 := by
        exact sum_congr rfl (fun z _ => by simp only [w,u,b,mul_pow,mul_assoc])
      _ = _ := (replica_product (fun x y => s x * s y * b x y) b).trans (by rw [hb])
  · calc
      _ = ∑ z : (V × V) × V × V,
          (s z.1.1 * b z.1.1 z.2.2) * (s z.2.1 * b z.1.2 z.2.1) := by
        exact sum_congr rfl (fun z _ => by unfold w v b; ring)
      _ = _ := (replica_cross (fun x y => s x * b x y) (fun x y => s y * b x y)).trans (by
        unfold b
        rw [hz,zero_mul])

theorem minor_bound (A : Matrix V V ℝ) (ha : ∀ x y, A x y = A y x)
    (s : V → ℝ) (hs : ∀ x, (s x)^2 = 1)
    (hz : (∑ x, ∑ y, s x * (A x y)^2) = 0) (hp : 0 < Matrix.trace (A*A)) :
    ((∑ x, ∑ y, s x * s y * (A x y)^2) / Matrix.trace (A*A))^2 ≤
      8 * (1 - Matrix.trace ((A*A)*(A*A)) / Matrix.trace (A*A)^2) := by
  apply (minor_sharp A ha s hs hz hp).trans
  nlinarith only [sq_nonneg (1 - Matrix.trace ((A*A)*(A*A)) / Matrix.trace (A*A)^2)]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.minor_sharp
#print axioms FieldParity.Local.Zero.minor_bound
