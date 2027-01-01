import CyclicTiles

/-! The local imbalance under an exponential change of product weights.
Rows may be unnormalized. -/
noncomputable section
namespace IsingCyclic
open Real Finset
open scoped Classical
variable {M : ℕ} {a D r : ℝ}

theorem geoBound {r : ℝ} (h : 0 ≤ r) (h' : r < 1) (n : ℕ) :
    ∑ i ∈ range n, r^i ≤ 1/(1-r) := by
  apply (le_div_iff₀ (by linarith : 0 < 1-r)).2
  linarith only [geom_sum_mul r n,pow_nonneg h n]

theorem geoTail (h : 0 ≤ r) (h' : r < 1) (R : ℕ) :
    ∑ i : Fin M, (if R < i.val then r^i.val else 0) ≤ r^R * (1/(1-r)) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if R < i then r^i else 0)]
  let f (i : ℕ) : ℝ := if R < i then r^i else 0
  have hlo : ∑ i ∈ range M, f i ≤ ∑ i ∈ range (R+M), f i :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun i _ _ => by unfold f; split <;> positivity)
  apply hlo.trans
  rw [sum_range_add]
  have hz : ∑ i ∈ range R, f i = 0 :=
    sum_eq_zero fun i hi => ite_eq_right (by have := mem_range.mp hi; omega)
  rw [hz,zero_add]
  calc
    _ ≤ ∑ i ∈ range M, r^R*r^i := by
      apply sum_le_sum
      intro i _
      unfold f
      rw [pow_add]
      split <;> first | exact le_rfl | positivity
    _ ≤ _ := by rw [← mul_sum];exact mul_le_mul_of_nonneg_left (geoBound h h' _) (by positivity)

variable {q : Fin M → Fin M → ℝ} {u : Fin M → ℝ}

structure Tail (q : Fin M → Fin M → ℝ) (u : Fin M → ℝ) (D a r : ℝ) : Prop where
  hD : 0 ≤ D
  ha : 0 < a
  hr : 0 ≤ r
  hr' : r < 1
  hu : ∀ i, 0 < u i
  hq : ∀ i j, 0 ≤ q i j
  total : ∀ i, ∑ j, q i j = u i
  lower : ∀ i k : Fin M, exp (-D*r^k.val)*u i ≤ ∑ j, if j ≤ k then q i j else 0
  upper : ∀ i j, q i j * exp (a*j.val) ≤ D*r^j.val*u i

def scale (D r : ℝ) := D*(1/(1-r))

def Z (q : Fin M → Fin M → ℝ) (R : ℕ) (a : ℝ) (i : Fin M) := ∑ j, tilt q R a i j

def localRatio (q : Fin M → Fin M → ℝ) (R : ℕ) (a : ℝ) (t i : Fin M) :=
  (∑ j, tilt q R a i j * localTest R t i j) / Z q R a i

theorem Tail.zpos (H : Tail q u D a r) (R : ℕ) (i : Fin M) :
    0 < Z q R a i := by
  apply lt_of_lt_of_le (H.hu i)
  rw [← H.total i]
  apply sum_le_sum
  intro j _
  apply le_mul_of_one_le_right (H.hq i j)
  have : 0 ≤ cost R j := by unfold cost;split <;> positivity
  exact one_le_exp_iff.mpr (mul_nonneg H.ha.le this)

theorem Tail.scale_ge (H : Tail q u D a r) : D ≤ scale D r := by
  exact le_mul_of_one_le_right H.hD
    ((le_div_iff₀ (by linarith [H.hr'] : 0 < 1-r)).2 (by linarith [H.hr]))

theorem Tail.zupper (H : Tail q u D a r) (R : ℕ) (i : Fin M) :
    Z q R a i ≤ exp (scale D r*r^R)*u i := by
  calc
    _ ≤ ∑ j, (q i j + D*u i*(if R < j.val then r^j.val else 0)) := by
      apply sum_le_sum
      intro j _
      unfold tilt cost
      split
      · linarith only [H.upper i j,H.hq i j]
      · simp
    _ ≤ (1+scale D r*r^R)*u i := by
      rw [sum_add_distrib,H.total,← mul_sum]
      have h := mul_le_mul_of_nonneg_left (geoTail (M:=M) H.hr H.hr' R)
        (mul_nonneg H.hD (H.hu i).le)
      unfold scale
      linarith only [h]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [add_comm];exact add_one_le_exp _) (H.hu i).le


theorem Tail.ratio_one (H : Tail q u D a r) (R : ℕ) (t i : Fin M)
    (h : ∀ j, localTest R t i j = 1) : localRatio q R a t i = 1 := by
  simp only [localRatio,h,mul_one]
  exact div_self (H.zpos R i).ne'

theorem Tail.ratio_le (H : Tail q u D a r) (R : ℕ) (t i : Fin M) :
    localRatio q R a t i ≤ 1 := by
  apply (div_le_one (H.zpos R i)).mpr
  apply sum_le_sum
  intro j _
  apply mul_le_of_le_one_right (mul_nonneg (H.hq i j) (exp_pos _).le)
  unfold localTest
  split <;> simp

theorem Tail.ratio_ge (H : Tail q u D a r) (R : ℕ) (t i : Fin M) :
    exp (-(D+scale D r)*r^(i-t).val) ≤ localRatio q R a t i := by
  have hn := H.hD.trans H.scale_ge
  have hd := H.hD
  have hr := H.hr
  by_cases h : (i-t).val < R
  · apply (le_div_iff₀ (H.zpos R i)).2
    have hnum : exp (-D*r^(i-t).val)*u i ≤ ∑ j, tilt q R a i j * localTest R t i j := by
      apply (H.lower i (i-t)).trans
      apply sum_le_sum
      intro j _
      split
      · rename_i hj
        have hj' : j.val ≤ (i-t).val := hj
        simp [localTest,tilt,cost,not_lt.mpr hj',show ¬R < j.val by omega]
      · have hp : 0 ≤ localTest R t i j := by unfold localTest;split <;> simp
        exact mul_nonneg (mul_nonneg (H.hq i j) (exp_pos _).le) hp
    apply le_trans _ hnum
    apply (mul_le_mul_of_nonneg_left (H.zupper R i) (exp_pos _).le).trans
    rw [← mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_right _ (H.hu _).le
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr H.hr'.le h.le) hn]
  · rw [H.ratio_one R t i (fun _ => ite_eq_right fun hh => h hh.1)]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

def credit (D r : ℝ) := exp (-(D+scale D r)*(1/(1-r)))

theorem Tail.test_mass [NeZero M] (H : Tail q u D a r) (R : ℕ) (t : Fin M) :
    credit D r ≤ ∏ i, localRatio q R a t i := by
  have hsum : (∑ i : Fin M, r^(i-t).val) ≤ 1/(1-r) := by
    rw [show (∑ i : Fin M, r^(i-t).val) = ∑ i : Fin M, r^i.val from
      Fintype.sum_equiv (Equiv.subRight t) _ _ (fun _ => rfl),
      Fin.sum_univ_eq_sum_range (fun i => r^i)]
    exact geoBound H.hr H.hr' _
  have h0 : 0 ≤ D+scale D r := by linarith [H.hD,H.scale_ge]
  calc
    _ ≤ ∏ i, exp (-(D+scale D r)*r^(i-t).val) := by
      rw [← exp_sum,← mul_sum]
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsum (by linarith))
    _ ≤ _ := prod_le_prod₀ (fun _ _ => (exp_pos _).le) (fun i _ => H.ratio_ge R t i)

end IsingCyclic
#print axioms IsingCyclic.geoBound
#print axioms IsingCyclic.geoTail
#print axioms IsingCyclic.Tail.zpos
#print axioms IsingCyclic.Tail.scale_ge
#print axioms IsingCyclic.Tail.zupper
#print axioms IsingCyclic.Tail.ratio_one
#print axioms IsingCyclic.Tail.ratio_le
#print axioms IsingCyclic.Tail.ratio_ge
#print axioms IsingCyclic.Tail.test_mass
