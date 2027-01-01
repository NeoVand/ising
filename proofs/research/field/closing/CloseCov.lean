import CloseMinor

/-! The minor estimate for connected spin insertions with arbitrary
one-point means. The crossed replica gives their product exactly. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset

theorem replica_covariance {I : Type} [Fintype I] (u v w : I → ℝ)
    (hw : ∀ i, (w i)^2 = 1) {B H P Q : ℝ}
    (hu : ∑ i, (u i)^2 = B) (hv : ∑ i, (v i)^2 = B)
    (ht : ∑ i, u i * v i = H)
    (hp : ∑ i, w i * (u i)^2 = P) (hz : ∑ i, w i * (v i)^2 = Q) :
    (P-Q)^2 ≤ 4 * (B - H) * (B + H) := by
  have minus : ∑ i, (u i - v i)^2 = 2 * (B - H) := by
    simp only [sub_sq,mul_assoc,sum_add_distrib,sum_sub_distrib,←mul_sum,hu,hv,ht]
    ring
  have plus : ∑ i, (w i * (u i + v i))^2 = 2 * (B + H) := by
    simp only [mul_pow,hw,one_mul,add_sq,mul_assoc,sum_add_distrib,←mul_sum,hu,hv,ht]
    ring
  have hit : ∑ i, (u i - v i) * (w i * (u i + v i)) = P-Q := by
    calc
      _ = ∑ i, (w i * (u i)^2 - w i * (v i)^2) := sum_congr rfl fun _ _ => by ring
      _ = P-Q := by rw [sum_sub_distrib,hp,hz]
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun i => u i - v i) (fun i => w i * (u i + v i))
  rw [hit,minus,plus] at hc
  exact hc.trans_eq (by ring)

theorem covariance_normalize {N H P L R : ℝ} (hn : 0 < N)
    (h : (P*N - L*R)^2 ≤ 4 * (N^2 - H) * (N^2 + H)) :
    (P/N - (L/N)*(R/N))^2 ≤ 8 * (1 - H/N^2) := by
  field_simp
  nlinarith only [h,sq_nonneg (N^2 - H)]

variable {V : Type} [Fintype V]

theorem minor_covariance (A : Matrix V V ℝ) (ha : ∀ x y, A x y = A y x)
    (s : V → ℝ) (hs : ∀ x, (s x)^2 = 1)
    (hp : 0 < Matrix.trace (A*A)) :
    ((∑ x, ∑ y, s x * s y * (A x y)^2) / Matrix.trace (A*A) -
      ((∑ x, ∑ y, s x * (A x y)^2) / Matrix.trace (A*A)) *
      ((∑ x, ∑ y, s y * (A x y)^2) / Matrix.trace (A*A)))^2 ≤
      8 * (1 - Matrix.trace ((A*A)*(A*A)) / Matrix.trace (A*A)^2) := by
  let u := fun z : (V × V) × V × V => A z.1.1 z.2.1 * A z.1.2 z.2.2
  let v := fun z : (V × V) × V × V => A z.1.1 z.2.2 * A z.1.2 z.2.1
  let w := fun z : (V × V) × V × V => s z.1.1 * s z.2.1
  let b := fun x y => (A x y)^2
  have hb : ∑ x, ∑ y, b x y = Matrix.trace (A*A) := replica_square A ha
  apply covariance_normalize hp
  refine replica_covariance u v w ?_ ?_ ?_ (replica_trace A ha) ?_ ?_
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
      _ = _ := replica_cross (fun x y => s x * b x y) (fun x y => s y * b x y)

theorem mean_swap (A : Matrix V V ℝ) (ha : ∀ x y, A x y = A y x) (s : V → ℝ) :
    ∑ x, ∑ y, s y * (A x y)^2 = ∑ x, ∑ y, s x * (A x y)^2 := by
  rw [sum_comm]
  refine sum_congr rfl (fun y _ => sum_congr rfl (fun x _ => ?_))
  rw [ha x y]

theorem cov_bound (A : Matrix V V ℝ) (ha : ∀ x y, A x y = A y x)
    (s : V → ℝ) (hs : ∀ x, (s x)^2 = 1) (hp : 0 < Matrix.trace (A*A)) :
    ((∑ x, ∑ y, s x * s y * (A x y)^2) / Matrix.trace (A*A) -
      ((∑ x, ∑ y, s x * (A x y)^2) / Matrix.trace (A*A))^2)^2 ≤
      8 * (1 - Matrix.trace ((A*A)*(A*A)) / Matrix.trace (A*A)^2) := by
  have h := minor_covariance A ha s hs hp
  rw [mean_swap A ha s,←sq] at h
  exact h

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.replica_covariance
#print axioms FieldParity.Local.Zero.minor_covariance
#print axioms FieldParity.Local.Zero.cov_bound
