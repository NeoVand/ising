import CloseCov
import CloseMinorOptimal

/-! Retaining the mean in the two spin-disagreement factors gives the
variance improvement for a noncentered spin insertion. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset

theorem variance_factor {D L N P M : ℝ} (hp : P^2 ≤ N^2)
    (hs : D + L = N^2 + P^2 - 2*M^2) (hh : (P*N-M^2)^2 ≤ D*L) :
    L ≤ N^2 - M^2 := by
  have hd : P^2-M^2 ≤ D := by
    rw [eq_sub_of_add_eq' hs] at hh
    by_contra! hc
    have ht := mul_pos (sub_pos.mpr hc) (sub_pos.mpr (show D < N^2-M^2 by linarith))
    nlinarith only [ht,hh,sq_nonneg (M*(N-P))]
  linarith only [hs,hd]

theorem covariance_cauchy {I : Type} [Fintype I] (u v z : I → ℝ)
    (hc : ∀ i, (z i)^3 = z i) (hb : ∀ i, (z i)^2 ≤ 1) {N P H M : ℝ}
    (hp : P^2 ≤ N^2)
    (hd : ∑ i, (u i - v i)^2 = 2 * (N^2 - H))
    (hu : ∑ i, z i * (u i)^2 = (P*N-M^2)/2)
    (hv : ∑ i, z i * (v i)^2 = -((P*N-M^2)/2))
    (hx : ∑ i, (z i)^2 * (u i)^2 = (N^2 + P^2 - 2*M^2)/4)
    (hy : ∑ i, (z i)^2 * (v i)^2 = (N^2 + P^2 - 2*M^2)/4) :
    (P*N-M^2)^2 ≤ 2 * (N^2 - H) * (N^2-M^2) := by
  let f := fun i => z i * (u i - v i)
  let g := fun i => (z i)^2 * (u i + v i)
  have ha : ∑ i, f i * g i = P*N - M^2 := by
    calc
      _ = ∑ i, (z i * (u i)^2 - z i * (v i)^2) := by
        apply sum_congr rfl
        intro i _
        calc
          _ = (z i)^3 * ((u i)^2 - (v i)^2) := by unfold f g; ring
          _ = _ := by rw [hc,mul_sub]
      _ = _ := by rw [sum_sub_distrib,hu,hv]; ring
  have hs : (∑ i, (f i)^2) + (∑ i, (g i)^2) = N^2 + P^2 - 2*M^2 := by
    rw [←sum_add_distrib]
    calc
      _ = ∑ i, 2 * ((z i)^2 * (u i)^2 + (z i)^2 * (v i)^2) := by
        apply sum_congr rfl
        intro i _
        have he : ((z i)^2)^2 = (z i)^2 := by
          calc
            _ = (z i)^3 * z i := by ring
            _ = _ := by rw [hc,sq]
        simp only [f,g,mul_pow,he]
        ring
      _ = _ := by rw [←mul_sum,sum_add_distrib,hx,hy]; ring
  have hm : ∑ i, (f i)^2 ≤ 2 * (N^2 - H) := by
    rw [←hd]
    apply sum_le_sum
    intro i _
    rw [show (f i)^2 = (z i)^2 * (u i - v i)^2 by exact mul_pow _ _ _]
    exact mul_le_of_le_one_left (sq_nonneg _) (hb i)
  have hh := sum_mul_sq_le_sq_mul_sq univ f g
  rw [ha] at hh
  have he := variance_factor hp hs hh
  exact hh.trans (mul_le_mul hm he (sum_nonneg fun i _ => sq_nonneg _) (
    le_trans (sum_nonneg (fun i _ => sq_nonneg (f i))) hm))

namespace Minor
variable {V : Type} [Fintype V]
theorem noncentered_sums (A : Matrix V V ℝ) (ha : ∀ x y, A x y = A y x)
    (s : V → ℝ) (hs : ∀ x, (s x)^2 = 1)
    :
    let M := ∑ x, ∑ y, s x * (A x y)^2
    let P := ∑ x, ∑ y, s x * s y * (A x y)^2
    let N := Matrix.trace (A*A)
    (∑ a, z s a * (u A a)^2) = (P*N-M^2)/2 ∧
    (∑ a, (z s a)^2 * (u A a)^2) = (N^2 + P^2 - 2*M^2)/4 := by
  intro M P N
  let b := fun x y => (A x y)^2
  let p := fun x y => s x * s y * b x y
  let l := fun x y => s x * b x y
  let r := fun x y => s y * b x y
  have hb : ∑ x, ∑ y, b x y = N := replica_square A ha
  have hp : ∑ x, ∑ y, p x y = P := rfl
  have hl : ∑ x, ∑ y, l x y = M := rfl
  have hr : ∑ x, ∑ y, r x y = M := by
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

end Minor
end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.variance_factor
#print axioms FieldParity.Local.Zero.covariance_cauchy
#print axioms FieldParity.Local.Zero.Minor.noncentered_sums
