import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Replica Cauchy estimate. The two products of entries on opposite
diagonals of a minor are u and v. Multiplying by the spin sign w does
not change the squared norm of their sum. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset

theorem replica_cauchy {I : Type} [Fintype I] (u v w : I → ℝ)
    (hw : ∀ i, (w i)^2 = 1) {B H P : ℝ}
    (hu : ∑ i, (u i)^2 = B) (hv : ∑ i, (v i)^2 = B)
    (ht : ∑ i, u i * v i = H)
    (hp : ∑ i, w i * (u i)^2 = P) (hz : ∑ i, w i * (v i)^2 = 0) :
    P^2 ≤ 4 * (B - H) * (B + H) := by
  have minus : ∑ i, (u i - v i)^2 = 2 * (B - H) := by
    simp only [sub_sq,mul_assoc,sum_add_distrib,sum_sub_distrib,←mul_sum,hu,hv,ht]
    ring
  have plus : ∑ i, (w i * (u i + v i))^2 = 2 * (B + H) := by
    simp only [mul_pow,hw,one_mul,add_sq,mul_assoc,sum_add_distrib,←mul_sum,hu,hv,ht]
    ring
  have hit : ∑ i, (u i - v i) * (w i * (u i + v i)) = P := by
    calc
      _ = ∑ i, (w i * (u i)^2 - w i * (v i)^2) := sum_congr rfl fun _ _ => by ring
      _ = P := by rw [sum_sub_distrib,hp,hz,sub_zero]
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun i => u i - v i) (fun i => w i * (u i + v i))
  rw [hit,minus,plus] at hc
  exact hc.trans_eq (by ring)

theorem replica_normalize {N H P : ℝ} (hn : 0 < N)
    (h : (P * N)^2 ≤ 4 * (N^2 - H) * (N^2 + H)) :
    (P/N)^2 ≤ 4 * (1 - (H/N^2)^2) := by
  field_simp
  nlinarith only [h]

variable {V : Type} [Fintype V]

theorem replica_product (b d : V → V → ℝ) :
    (∑ z : (V × V) × V × V, b z.1.1 z.2.1 * d z.1.2 z.2.2) =
      (∑ x, ∑ y, b x y) * ∑ i, ∑ j, d i j := by
  simp only [Fintype.sum_prod_type,←mul_sum,←sum_mul]

theorem replica_cross (b d : V → V → ℝ) :
    (∑ z : (V × V) × V × V, b z.1.1 z.2.2 * d z.1.2 z.2.1) =
      (∑ x, ∑ y, b x y) * ∑ i, ∑ j, d i j := by
  simp only [Fintype.sum_prod_type,←mul_sum,←sum_mul]

theorem replica_square (A : Matrix V V ℝ) (ha : ∀ x y, A x y = A y x) :
    (∑ x, ∑ y, (A x y)^2) = Matrix.trace (A*A) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [ha y x,sq]

theorem replica_trace (A : Matrix V V ℝ) (ha : ∀ x y, A x y = A y x) :
    (∑ z : (V × V) × V × V, (A z.1.1 z.2.1 * A z.1.2 z.2.2) *
      (A z.1.1 z.2.2 * A z.1.2 z.2.1)) = Matrix.trace ((A*A)*(A*A)) := by
  simp only [Fintype.sum_prod_type,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [ha i y,ha x j]
  ring

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.replica_cauchy
#print axioms FieldParity.Local.Zero.replica_normalize
#print axioms FieldParity.Local.Zero.replica_trace
