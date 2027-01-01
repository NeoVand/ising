import SpinPhysical
open Finset
noncomputable section
namespace Spin

/-! # Positivity of the transfer spectrum

The vertical kernel is a strictly positive Gram matrix, indexed by
subsets. The top eigenvalue is simple by strict positivity of every
entry of the normalized transition. -/

variable {T : Type} [Fintype T] [DecidableEq T]

def mixed (g : Fn T) (A : Finset T) := ∑ X, hit A X * g X

theorem gram_kernel (u : ℝ) (X Y : Finset T) :
    (1+u)^#(Y ∩ X) = ∑ A, u^A.card * hit A X * hit A Y := by
  rw [expansions]
  have ht : Y.powerset = (univ.filter fun A : Finset T => A ⊆ Y) := by ext; simp
  rw [ht, sum_filter]
  refine sum_congr rfl fun A _ => ?_
  by_cases h : A ⊆ Y <;> simp [hit,h]

theorem gram (u : ℝ) (g : Fn T) :
    (∑ X, g X * ∑ Y, (1+u)^#(Y ∩ X) * g Y) =
      ∑ A : Finset T, u^A.card * (mixed g A)^2 := by
  simp_rw [gram_kernel, sum_mul, mul_sum]
  have he (X : Finset T) :
      (∑ Y, ∑ A : Finset T, g X * (u^A.card * hit A X * hit A Y * g Y)) =
      ∑ A : Finset T, u^A.card * (hit A X*g X) * mixed g A := by
    rw [sum_comm]
    refine sum_congr rfl fun A _ => ?_
    unfold mixed
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [← sum_mul, ← mul_sum]
  unfold mixed
  ring

theorem upper_zeta_ne {g : Fn T} (hg : g ≠ 0) :
    ∃ A, mixed g A ≠ 0 := by
  have hs : (univ.filter fun X : Finset T => g X ≠ 0).Nonempty := by
    by_contra! h
    exact hg (by funext X; simpa using (Finset.filter_eq_empty_iff.mp h (mem_univ X)))
  obtain ⟨A,hA,hmax⟩ := exists_max_image _ card hs
  have hA' := (mem_filter.mp hA).2
  refine ⟨A, ?_⟩
  unfold mixed
  rw [sum_eq_single A]
  · simpa [hit] using hA'
  · intro B _ hB
    by_cases h : A ⊆ B
    · have hb : g B = 0 := by
        by_contra hne
        exact not_lt_of_ge (hmax B (mem_filter.mpr ⟨mem_univ _,hne⟩))
          (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h, Ne.symm hB⟩))
      rw [hb, mul_zero]
    · simp [hit,h]
  · simp

theorem gram_strict {u : ℝ} (hu : 0 < u) {g : Fn T} (hg : g ≠ 0) :
    0 < ∑ X, g X * ∑ Y, (1+u)^#(Y ∩ X) * g Y := by
  rw [gram]
  obtain ⟨A,hA⟩ := upper_zeta_ne hg
  exact sum_pos' (fun _ _ => by positivity)
    ⟨A,mem_univ _,mul_pos (pow_pos hu _) (sq_pos_of_ne_zero hA)⟩

omit [Fintype T] in
theorem weighted_vertical (P : Plane T) (u z : ℝ) (X Y : Finset T) :
    matrix P u z X Y = (1+u)^#(Y ∩ X) * matrix P u z ∅ Y := by
  rw [monomial_matrix, monomial_matrix, inter_empty, card_empty, pow_zero]
  ring

theorem weighted_positive (P : Plane T) {u z : ℝ} (hu : 0 < u) (hz : 0 < z)
    {f : Fn T} (hf : f ≠ 0) :
    0 < ∑ X, (matrix P u z ∅ X * f X) * evolve (matrix P u z) f X := by
  let g := fun X => matrix P u z ∅ X * f X
  have hg : g ≠ 0 := by
    intro heq
    apply hf
    funext x
    exact (mul_eq_zero.mp (congrFun heq x)).resolve_left (matrix_pos P hu.le hz _ _).ne'
  have hk (x : Finset T) :
      evolve (matrix P u z) f x = ∑ y, (1+u)^#(y ∩ x) * g y := by
    unfold evolve
    refine sum_congr rfl fun y _ => ?_
    rw [weighted_vertical P u z x y, mul_assoc]
  simp_rw [hk]
  exact gram_strict hu hg

theorem eigen_pos (P : Plane T) {u z : ℝ} (hu : 0 < u) (hz : 0 < z)
    {f : Fn T} (hf : f ≠ 0) {r : ℝ} (he : ∀ x, evolve (matrix P u z) f x = r * f x) :
    0 < r := by
  have hh := weighted_positive P hu hz hf
  have h0 : (0:ℝ) ≤ ∑ X, matrix P u z ∅ X * (f X)^2 :=
    sum_nonneg fun _ _ => mul_nonneg (matrix_pos _ hu.le hz _ _).le (sq_nonneg _)
  by_contra! h
  have ht := mul_nonpos_of_nonpos_of_nonneg h h0
  rw [mul_sum] at ht
  refine not_lt_of_ge ht (lt_of_lt_of_eq hh ?_)
  refine sum_congr rfl fun X _ => ?_
  rw [he]
  ring

/-- Any real eigenvalue of the stationary transition is positive. The underlying Ising transfer has the same signs. -/
theorem kernel_eigen_pos (P : Plane T) {u z : ℝ} (hu : 0 < u) (hz : 0 < z)
    {v : Fn T} (hv : ∀ x, 0 < v x) {lam : ℝ} (hl : 0 < lam)
    (hper : ∀ x, evolve (matrix P u z) v x = lam * v x)
    {f : Fn T} (hf : f ≠ 0) {r : ℝ}
    (he : ∀ x, evolve (kernel (matrix P u z) v) f x = r * f x) :
    0 < r := by
  let g := fun x => v x * f x
  have hg : g ≠ 0 := by
    intro h
    exact hf (funext fun x => (mul_eq_zero.mp (congrFun h x)).resolve_left (hv x).ne')
  have he' (x : Finset T) : evolve (matrix P u z) g x = (lam*r)*g x := by
    calc
      _ = (lam * v x) * evolve (kernel (matrix P u z) v) f x := by
        unfold evolve
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [kernel, hper]
        have h := hv x
        unfold g
        field_simp
      _ = _ := by rw [he]; unfold g; ring
  exact pos_of_mul_pos_right (eigen_pos P hu hz hg he') hl.le


/-- A positive stochastic kernel strictly increases the minimum and
strictly decreases the maximum of each nonconstant function. -/
theorem eigen_lt_one {α : Type} [Fintype α] {W : α → α → ℝ}
    (hp : ∀ x y, 0 < W x y) (h1 : ∀ x, ∑ y, W x y = 1)
    {f : α → ℝ} (h : ∃ x y, f x ≠ f y)
    {r : ℝ} (he : ∀ x, evolve W f x = r*f x) :
    r < 1 := by
  obtain ⟨x,y,hxy⟩ := h
  let _ : Nonempty α := ⟨x⟩
  obtain ⟨i,_,hi⟩ := exists_max_image univ f univ_nonempty
  obtain ⟨j,_,hj⟩ := exists_min_image univ f univ_nonempty
  have hij : f j < f i := by
    rcases lt_or_gt_of_ne hxy with hlt|hlt
    · exact lt_of_le_of_lt (hj _ (mem_univ _)) (hlt.trans_le (hi _ (mem_univ _)))
    · exact lt_of_le_of_lt (hj _ (mem_univ _)) (hlt.trans_le (hi _ (mem_univ _)))
  have hmax : r*f i < f i := by
    rw [← he i]
    calc
      _ < ∑ y, W i y * f i := sum_lt_sum
        (fun y hy => mul_le_mul_of_nonneg_left (hi y hy) (hp i y).le)
        ⟨j,mem_univ _,mul_lt_mul_of_pos_left hij (hp i j)⟩
      _ = _ := by rw [← sum_mul, h1, one_mul]
  have hmin : f j < r*f j := by
    rw [← he j]
    calc
      _ = ∑ y, W j y * f j := by rw [← sum_mul, h1, one_mul]
      _ < _ := sum_lt_sum (fun y hy => mul_le_mul_of_nonneg_left
        (hj y hy) (hp j y).le) ⟨i,mem_univ _,mul_lt_mul_of_pos_left hij (hp j i)⟩
  by_contra! hr
  linarith [mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hij.le)]

theorem eigen_interval (P : Plane T) {u z : ℝ} (hu : 0 < u) (hz : 0 < z)
    {v : Fn T} (hv : ∀ x, 0 < v x) {lam : ℝ} (hl : 0 < lam)
    (hper : ∀ x, evolve (matrix P u z) v x = lam * v x)
    {f : Fn T} (hf : ∃ x y, f x ≠ f y) {r : ℝ}
    (he : ∀ x, evolve (kernel (matrix P u z) v) f x = r * f x) :
    0 < r ∧ r < 1 := by
  have h0 : f ≠ 0 := by
    intro h
    obtain ⟨x,y,hxy⟩ := hf
    exact hxy (by simp [h])
  obtain ⟨H⟩ := comparable ∅ (matrix_pos P hu.le hz)
  exact ⟨kernel_eigen_pos P hu hz hv hl hper h0 he,
    eigen_lt_one (kernel_pos H hv) (kernel_one H hv) hf he⟩

end Spin

#print axioms Spin.gram_kernel
#print axioms Spin.gram
#print axioms Spin.upper_zeta_ne
#print axioms Spin.gram_strict
#print axioms Spin.weighted_vertical
#print axioms Spin.weighted_positive
#print axioms Spin.eigen_pos
#print axioms Spin.kernel_eigen_pos
#print axioms Spin.eigen_lt_one
#print axioms Spin.eigen_interval
