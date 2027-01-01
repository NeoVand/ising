import CloseMinorRestricted

/-! The sharp replica inequality for a balanced sign. For two states,
the identity transfer with opposite signs gives equality. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset

namespace Minor
variable {V : Type} [Fintype V]

def tensor (b d : V → V → ℝ) (a : Quad V) :=
  b a.1.1 a.2.1 * d a.1.2 a.2.2

theorem tensor_sum (b d : V → V → ℝ) :
    (∑ a, tensor b d a) = (∑ x, ∑ y, b x y) * ∑ i, ∑ j, d i j :=
  replica_product b d

def u (A : Matrix V V ℝ) (a : Quad V) := A a.1.1 a.2.1 * A a.1.2 a.2.2

theorem marked_sums (A : Matrix V V ℝ) (ha : ∀ x y, A x y = A y x)
    (s : V → ℝ) (hs : ∀ x, (s x)^2 = 1)
    (hz : (∑ x, ∑ y, s x * (A x y)^2) = 0) :
    let P := ∑ x, ∑ y, s x * s y * (A x y)^2
    let N := Matrix.trace (A*A)
    (∑ a, z s a * (u A a)^2) = P*N/2 ∧
    (∑ a, (z s a)^2 * (u A a)^2) = (N^2 + P^2)/4 := by
  intro P N
  let b := fun x y => (A x y)^2
  let p := fun x y => s x * s y * b x y
  let l := fun x y => s x * b x y
  let r := fun x y => s y * b x y
  have hb : ∑ x, ∑ y, b x y = N := replica_square A ha
  have hp : ∑ x, ∑ y, p x y = P := rfl
  have hl : ∑ x, ∑ y, l x y = 0 := hz
  have hr : ∑ x, ∑ y, r x y = 0 := by
    rw [sum_comm,←hl]
    refine sum_congr rfl (fun y _ => sum_congr rfl (fun x _ => ?_))
    unfold r l b
    rw [ha x y]
  constructor
  · calc
      _ = ∑ a, (tensor p b a + tensor b p a - tensor l r a - tensor r l a) / 4 := by
        apply sum_congr rfl
        intro a _
        unfold tensor p b l r u z
        ring
      _ = _ := by
        simp only [div_eq_mul_inv,←sum_mul,sum_add_distrib,sum_sub_distrib,tensor_sum,hb,hp,hl,hr]
        ring
  · calc
      _ = ∑ a, (tensor b b a + tensor p p a - tensor l l a - tensor r r a) / 4 := by
        apply sum_congr rfl
        intro a _
        unfold z
        rw [mul_pow,(sign_diff (hs _) (hs _)).2.2,(sign_diff (hs _) (hs _)).2.2]
        unfold tensor p b l r u
        ring
      _ = _ := by
        simp only [div_eq_mul_inv,←sum_mul,sum_add_distrib,sum_sub_distrib,tensor_sum,hb,hp,hl,hr]
        ring

theorem marked_le (A : Matrix V V ℝ) (ha : ∀ x y, A x y = A y x)
    (s : V → ℝ) (hs : ∀ x, (s x)^2 = 1) :
    (∑ x, ∑ y, s x * s y * (A x y)^2)^2 ≤ Matrix.trace (A*A)^2 := by
  rw [←replica_square A ha]
  apply sq_le_sq.mpr
  apply le_trans _ (le_abs_self _)
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro y _
  have h (i) : |s i| = 1 := by rcases sq_eq_one_iff.mp (hs i) with he|he <;> simp [he]
  simp only [abs_mul,h,abs_of_nonneg (sq_nonneg (A x y)),one_mul,le_refl]

theorem minor_energy (A : Matrix V V ℝ) (ha : ∀ x y, A x y = A y x) :
    ∑ a, (u A a - u A (swap a))^2 =
      2 * (Matrix.trace (A*A)^2 - Matrix.trace ((A*A)*(A*A))) := by
  have hu : ∑ a, (u A a)^2 = Matrix.trace (A*A)^2 := by
    simp only [u,mul_pow]
    exact (replica_product (fun x y => (A x y)^2) (fun x y => (A x y)^2)).trans
      (by rw [replica_square A ha,sq])
  have hv : ∑ a, (u A (swap a))^2 = Matrix.trace (A*A)^2 :=
    (flip_sum (fun a => (u A a)^2)).symm.trans hu
  have ht : ∑ a, u A a * u A (swap a) = Matrix.trace ((A*A)*(A*A)) := replica_trace A ha
  simp only [sub_sq,mul_assoc,sum_add_distrib,sum_sub_distrib,←mul_sum,hu,hv,ht]
  ring

end Minor
open Minor

theorem minor_optimal {V : Type} [Fintype V] (A : Matrix V V ℝ)
    (ha : ∀ x y, A x y = A y x) (s : V → ℝ) (hs : ∀ x, (s x)^2 = 1)
    (hz : (∑ x, ∑ y, s x * (A x y)^2) = 0) (hp : 0 < Matrix.trace (A*A)) :
    ((∑ x, ∑ y, s x * s y * (A x y)^2) / Matrix.trace (A*A))^2 ≤
      2 * (1 - Matrix.trace ((A*A)*(A*A)) / Matrix.trace (A*A)^2) := by
  obtain ⟨h1,h2⟩ := marked_sums A ha s hs hz
  field_simp
  have hv := signed_minor_cauchy (u A) (fun a => u A (swap a)) (z s)
    (fun a => (spin_sign s hs a).1) (fun a => (spin_sign s hs a).2)
    (marked_le A ha s hs) (minor_energy A ha) h1 (by
      rw [←h1,flip_sum (fun a => z s a * (u A a)^2)]
      simp only [flip_sign,neg_mul,sum_neg_distrib,neg_neg])
    h2 (by
      rw [←h2,flip_sum (fun a => (z s a)^2 * (u A a)^2)]
      simp only [flip_sign,neg_sq])
  linarith only [hv]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.Minor.marked_sums
#print axioms FieldParity.Local.Zero.Minor.minor_energy
#print axioms FieldParity.Local.Zero.minor_optimal
