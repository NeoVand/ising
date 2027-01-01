import CloseCovVariance

/-! Connected correlation, variance and transfer purity. No assumption
on the mean sign or positivity of the individual matrix entries. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset Minor

variable {V : Type} [Fintype V]

theorem cov_variance (A : Matrix V V ℝ) (ha : ∀ x y, A x y = A y x)
    (s : V → ℝ) (hs : ∀ x, (s x)^2 = 1) (hp : 0 < Matrix.trace (A*A)) :
    ((∑ x, ∑ y, s x * s y * (A x y)^2) / Matrix.trace (A*A) -
      ((∑ x, ∑ y, s x * (A x y)^2) / Matrix.trace (A*A))^2)^2 ≤
      2 * (1 - Matrix.trace ((A*A)*(A*A)) / Matrix.trace (A*A)^2) *
        (1 - ((∑ x, ∑ y, s x * (A x y)^2) / Matrix.trace (A*A))^2) := by
  obtain ⟨h1,h2⟩ := noncentered_sums A ha s hs
  have hv := covariance_cauchy (u A) (fun a => u A (swap a)) (z s)
    (fun a => (spin_sign s hs a).1) (fun a => (spin_sign s hs a).2)
    (marked_le A ha s hs) (minor_energy A ha) h1 (by
      rw [←h1,flip_sum (fun a => z s a * (u A a)^2)]
      simp only [flip_sign,neg_mul,sum_neg_distrib,neg_neg])
    h2 (by
      rw [←h2,flip_sum (fun a => (z s a)^2 * (u A a)^2)]
      simp only [flip_sign,neg_sq])
  field_simp
  linarith only [hv]

theorem cov_optimal (A : Matrix V V ℝ) (ha : ∀ x y, A x y = A y x)
    (s : V → ℝ) (hs : ∀ x, (s x)^2 = 1) (hp : 0 < Matrix.trace (A*A)) :
    ((∑ x, ∑ y, s x * s y * (A x y)^2) / Matrix.trace (A*A) -
      ((∑ x, ∑ y, s x * (A x y)^2) / Matrix.trace (A*A))^2)^2 ≤
      2 * (1 - Matrix.trace ((A*A)*(A*A)) / Matrix.trace (A*A)^2) := by
  have hn : 0 ≤ 1 - Matrix.trace ((A*A)*(A*A)) / Matrix.trace (A*A)^2 := by
    have hb := le_trans (sq_nonneg _) (cov_bound A ha s hs hp)
    linarith only [hb]
  exact (cov_variance A ha s hs hp).trans
    (mul_le_of_le_one_right (mul_nonneg (by norm_num) hn) (sub_le_self _ (sq_nonneg _)))

theorem minor_covariance_optimal (A : Matrix V V ℝ) (ha : ∀ x y, A x y = A y x)
    (s : V → ℝ) (hs : ∀ x, (s x)^2 = 1) (hp : 0 < Matrix.trace (A*A)) :
    ((∑ x, ∑ y, s x * s y * (A x y)^2) / Matrix.trace (A*A) -
      ((∑ x, ∑ y, s x * (A x y)^2) / Matrix.trace (A*A)) *
      ((∑ x, ∑ y, s y * (A x y)^2) / Matrix.trace (A*A)))^2 ≤
      2 * (1 - Matrix.trace ((A*A)*(A*A)) / Matrix.trace (A*A)^2) := by
  rw [mean_swap A ha s,←sq]
  exact cov_optimal A ha s hs hp

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.cov_variance
#print axioms FieldParity.Local.Zero.cov_optimal
#print axioms FieldParity.Local.Zero.minor_covariance_optimal
