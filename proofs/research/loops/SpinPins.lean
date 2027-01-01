import SpinTrace
open Finset
noncomputable section
namespace Spin

/-! # Spatial mixing between arbitrarily prescribed pins

A vertex has nonnegative integer height. A change of boundary data is
permitted only at height zero, and traversing a single edge decreases
height by at most one. The other pinned bits may be fixed arbitrarily. -/

variable {V X : Type} [DecidableEq V] [Fintype V]
    {g : V → X → ℝ} {p u z : ℝ}

def restR (G : Net V) (u : ℝ) (i : V) (F : Finset V → ℝ) (A : Finset V) :=
  ∑ B ∈ remSets G i, u^B.card * (F (A ∪ B) - F (insert i (A ∪ B)))

def changeR (G : Net V) (g : V → X → ℝ) (u z : ℝ) (x y : X) (A : Finset V) :=
  moment G g u z A x - moment G g u z A y

theorem change_eq (G : Net V) (g : V → X → ℝ) (p u z : ℝ) (x y : X)
    (i : V) (A : Finset V) (hi : i ∉ A) (he : g i x = g i y) :
    let b := (1-p)*z
    let F := changeR G g u z x y
    F (insert i A) = p * F A + (b-p+b*u*g i x) * (F A - F (insert i A)) +
      b*(1+u*g i x)*restR G u i F A := by
  let F := changeR G g u z x y
  have hh : F (insert i A) = z * (1+u*g i x) *
      ∑ B ∈ (G.adj i).powerset, u^B.card * (F (A ∪ B) - F (insert i (A ∪ B))) := by
    unfold F changeR
    rw [local_eq G g u z i A hi x, local_eq G g u z i A hi y, ← he, ← mul_sub,
      ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  rw [← sum_erase_add _ _ (mem_powerset.mpr (empty_subset (G.adj i))),
    card_empty,pow_zero,one_mul,union_empty] at hh
  dsimp only
  unfold restR remSets
  unfold F at hh
  linear_combination (1-p)*hh

omit [Fintype V] in
theorem restR_abs (G : Net V) (i : V) (A : Finset V) (F : Finset V → ℝ)
    {M : ℝ} (hm : 0 ≤ M) (hu : 0 ≤ u)
    (hh : ∀ B ⊆ G.adj i,
      |F (A ∪ B)| ≤ M*cost (A ∪ B) ∧ |F (insert i (A ∪ B))| ≤ M*cost (insert i (A ∪ B))) :
    |restR G u i F A| ≤ 5*M*cost A*bump u := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rem_budget G i hu)
    (show 0 ≤ 5*M*cost A from mul_nonneg (by positivity) (cost_pos _).le))
  rw [mul_sum]
  refine sum_le_sum fun B hb => ?_
  obtain ⟨h1,h2⟩ := hh B (mem_powerset.mp (mem_erase.mp hb).2)
  have hx : |F (A ∪ B) - F (insert i (A ∪ B))| ≤ 5*M*(cost A*cost B) := by
    refine (abs_sub _ _).trans ?_
    linarith only [h1,h2,mul_le_mul_of_nonneg_left (cost_insert_le (A ∪ B) i) hm,
      mul_le_mul_of_nonneg_left (cost_union A B) hm]
  rw [abs_mul,abs_of_nonneg (pow_nonneg hu _)]
  exact (mul_le_mul_of_nonneg_left hx (pow_nonneg hu _)).trans_eq (by ring)

theorem moment_unit (G : Net V) (hg : ∀ i x, 0 ≤ g i x) (hu : 0 ≤ u)
    (hz : 0 ≤ z) (A : Finset V) (x : X) :
    0 ≤ moment G g u z A x ∧ moment G g u z A x ≤ 1 := by
  have hp := part_pos G hg hu hz x
  have ht (S) : 0 ≤ wt G g u z x S / part G g u z x := by
    refine div_nonneg ?_ hp.le
    unfold wt
    exact mul_nonneg (by positivity) (prod_nonneg fun i _ =>
      add_nonneg zero_le_one (mul_nonneg hu (hg i x)))
  constructor
  · refine sum_nonneg fun S _ => mul_nonneg ?_ (ht S)
    unfold hit; split <;> norm_num
  · rw [← moment_empty G hg hu hz x]
    refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_right ?_ (ht S)
    simp only [hit,empty_subset,ite_true]
    split <;> norm_num

theorem change_scalar (hr : Regime p u z) {c a d e D M : ℝ}
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hm : 0 ≤ M)
    (ha : |a| ≤ M) (hd : |d| ≤ 5*M) (he : |e| ≤ 5*M*bump u)
    (h : let b := (1-p)*z
         D = p*a + (b-p+b*u*c)*d + b*(1+u*c)*e) :
    |D| ≤ 2*M := by
  let b := (1-p)*z
  have hp := hr.nonneg
  have hu := hr.interaction.le
  have hb : p ≤ b := hr.lower
  have hb0 := hp.trans hb
  have ht : 0 ≤ b-p := sub_nonneg.mpr hb
  have hs := hr.budget
  change b-p+b*bump u+4*(b*u)*(1+bump u) ≤ 1/5 at hs
  change D = p*a + (b-p+b*u*c)*d + b*(1+u*c)*e at h
  rw [h]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hp,
    abs_of_nonneg (show 0 ≤ b-p+b*u*c by positivity),
    abs_of_nonneg (show 0 ≤ b*(1+u*c) by positivity)]
  have hbump := bump_pos hu
  have hca := (mul_le_mul_of_nonneg_left ha hp).trans (mul_le_of_le_one_left hm hr.prob)
  have hcd : (b-p+b*u*c)*|d| ≤ (b-p+b*u)*(5*M) :=
    mul_le_mul (by linarith [mul_le_of_le_one_right (mul_nonneg hb0 hu) hc1]) hd
      (abs_nonneg _) (by positivity)
  have hce : b*(1+u*c)*|e| ≤ b*(1+u)*(5*M*bump u) :=
    mul_le_mul (mul_le_mul_of_nonneg_left
      (by linarith [mul_le_of_le_one_right hu hc1]) hb0) he (abs_nonneg _) (by positivity)
  linarith only [hca,hcd,hce,mul_le_mul_of_nonneg_right hs hm,
    mul_nonneg (mul_nonneg (mul_nonneg hb0 hu) (show 0 ≤ 1+bump u by positivity)) hm]

/-- Uniform decay for every finite graph, both parameter regimes,
and all choices of pins in [0,1]. -/
theorem pinned_mixing (G : Net V) (hr : Regime p u z)
    (hg : ∀ i x, 0 ≤ g i x) (hg1 : ∀ i x, g i x ≤ 1)
    (x y : X) (r : V → ℕ)
    (stepR : ∀ i j, j ∈ G.adj i → r i ≤ r j + 1)
    (agree : ∀ i, 0 < r i → g i x = g i y)
    (k : ℕ) (A : Finset V) (hA : ∀ i ∈ A, k ≤ r i) :
    |changeR G g u z x y A| ≤ (1/2:ℝ)^k * cost A := by
  have hu := hr.interaction.le
  have hz := hr.occupied.le
  induction k generalizing A with
  | zero =>
    have hx := moment_unit G hg hu hz A x
    have hy := moment_unit G hg hu hz A y
    unfold changeR
    rw [pow_zero,one_mul]
    exact (abs_le.mpr ⟨by linarith,by linarith⟩ : |_ - _| ≤ (1 : ℝ)).trans (cost_one A)
  | succ k ih =>
    by_cases h : A = ∅
    · rw [h, changeR,moment_empty G hg hu hz,moment_empty G hg hu hz,sub_self,abs_zero]
      exact mul_nonneg (by positivity) (cost_pos _).le
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
    have hri := hA i hi
    let B := A.erase i
    let F := changeR G g u z x y
    let M := (1/2:ℝ)^k
    have hm : 0 ≤ M := by unfold M; positivity
    have hb : i ∉ B := notMem_erase _ _
    have hB : ∀ j ∈ B, k ≤ r j := fun j hj =>
      Nat.le_of_succ_le (hA _ (mem_erase.mp hj).2)
    have hloc (C : Finset V) (hC : C ⊆ G.adj i) :
        |F (B ∪ C)| ≤ M * cost (B ∪ C) ∧
          |F (insert i (B ∪ C))| ≤ M*cost (insert i (B ∪ C)) := by
      have hU (j) (hj : j ∈ B ∪ C) : k ≤ r j := by
        rcases mem_union.mp hj with h | h
        · exact hB _ h
        have := stepR i j (hC h)
        omega
      refine ⟨ih _ hU,ih _ ?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl | h
      · omega
      · exact hU _ h
    have ha : |F B| ≤ M * cost B := ih _ hB
    have hd : |F B - F (insert i B)| ≤ 5*(M*cost B) := by
      have hiB := (hloc ∅ (empty_subset _)).2
      rw [union_empty,cost_insert hb] at hiB
      exact (abs_sub _ _).trans (by linarith)
    have he : |restR G u i F B| ≤ 5*(M*cost B)*bump u :=
      (restR_abs G i B F hm hu hloc).trans_eq (by ring)
    have hs := change_scalar hr (hg i x) (hg1 i x)
      (mul_nonneg hm (cost_pos B).le) ha hd he
      (change_eq G g p u z x y i B hb (agree i (by omega)))
    rw [show A = insert i B from (insert_erase hi).symm,cost_insert hb,pow_succ]
    exact hs.trans_eq (by unfold M; ring)

def addPin (g : V → X → ℝ) (i : V) (x x' : X) :=
  g i x = 0 ∧ g i x' = 1 ∧ ∀ j, j ≠ i → g j x' = g j x

theorem pin_ratio (G : Net V) (hg : ∀ i x, 0 ≤ g i x) (hu : 0 ≤ u) (hz : 0 ≤ z)
    {i : V} {x x' : X} (ha : addPin g i x x') :
    part G g u z x' / part G g u z x = 1 + u * moment G g u z {i} x := by
  have he (S : Finset V) : wt G g u z x' S = (1 + u * hit {i} S) * wt G g u z x S := by
    unfold wt
    by_cases hi : i ∈ S
    · have hh : ∏ j ∈ S.erase i, (1 + u*g j x') = ∏ j ∈ S.erase i, (1 + u*g j x) := by
        exact prod_congr rfl fun j hj => by rw [ha.2.2 j (mem_erase.mp hj).1]
      rw [← prod_erase_mul _ _ hi, ← prod_erase_mul S (fun j => 1 + u*g j x) hi,
        hh,ha.1,ha.2.1]
      simp [hit,hi]
      ring
    · have hh : ∏ j ∈ S, (1 + u*g j x') = ∏ j ∈ S, (1 + u*g j x) := by
        exact prod_congr rfl fun j hj => by rw [ha.2.2 j (by rintro rfl; contradiction)]
      simp [hh,hit,hi]
  rw [← moment_empty G hg hu hz x]
  change (∑ S, wt G g u z x' S) / _ = _
  rw [sum_div,moment,moment,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [he,show hit (∅ : Finset V) S = 1 by simp [hit]]
  ring

theorem pinned_cross (G : Net V) (hr : Regime p u z)
    (hg : ∀ i x, 0 ≤ g i x) (hg1 : ∀ i x, g i x ≤ 1)
    {x x' y y' : X} {i : V} (hx : addPin g i x x') (hy : addPin g i y y')
    (r : V → ℕ) (stepR : ∀ i j, j ∈ G.adj i → r i ≤ r j + 1)
    (agree : ∀ i, 0 < r i → g i x = g i y) :
    |(part G g u z x' / part G g u z x) / (part G g u z y' / part G g u z y) - 1| ≤
      4*u*(1/2:ℝ)^(r i) := by
  have hu := hr.interaction.le
  have hz := hr.occupied.le
  have hm := pinned_mixing G hr hg hg1 x y r stepR agree (r i) {i} (by simp)
  have hc : cost ({i} : Finset V) = 4 := by simp [cost]
  rw [hc,changeR] at hm
  have hb : 1 ≤ 1 + u * moment G g u z {i} y :=
    le_add_of_nonneg_right (mul_nonneg hu (moment_unit G hg hu hz {i} y).1)
  rw [pin_ratio G hg hu hz hx,pin_ratio G hg hu hz hy,div_sub_one (by linarith : 1 +
    u * moment G g u z {i} y ≠ 0),add_sub_add_left_eq_sub,← mul_sub,abs_div,
    abs_of_pos (by linarith : 0 < 1 + u * moment G g u z {i} y),abs_mul,abs_of_nonneg hu]
  refine (div_le_self (by positivity) hb).trans ?_
  exact (mul_le_mul_of_nonneg_left hm hu).trans_eq (by ring)

theorem pinned_log_cross (G : Net V) (hr : Regime p u z)
    (hg : ∀ i x, 0 ≤ g i x) (hg1 : ∀ i x, g i x ≤ 1)
    {x x' y y' : X} {i : V} (hx : addPin g i x x') (hy : addPin g i y y')
    (r : V → ℕ) (stepR : ∀ i j, j ∈ G.adj i → r i ≤ r j + 1)
    (agree : ∀ i, 0 < r i → g i x = g i y) :
    |Real.log (part G g u z x' / part G g u z x) -
      Real.log (part G g u z y' / part G g u z y)| ≤ 4*u*(1/2:ℝ)^(r i) := by
  have hp := part_pos G hg hr.interaction.le hr.occupied.le
  have hl {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : |a/b - 1| ≤ d) :
      Real.log a - Real.log b ≤ d := by
    rw [← Real.log_div ha.ne' hb.ne']
    exact (Real.log_le_sub_one_of_pos (div_pos ha hb)).trans (le_trans (le_abs_self _) hd)
  apply abs_sub_le_iff.mpr
  exact ⟨hl (div_pos (hp _) (hp _)) (div_pos (hp _) (hp _))
    (pinned_cross G hr hg hg1 hx hy r stepR agree),
    hl (div_pos (hp _) (hp _)) (div_pos (hp _) (hp _))
    (pinned_cross G hr hg hg1 hy hx r stepR (fun j hj => (agree j hj).symm))⟩

end Spin

#print axioms Spin.change_eq
#print axioms Spin.restR_abs
#print axioms Spin.moment_unit
#print axioms Spin.change_scalar
#print axioms Spin.pinned_mixing
#print axioms Spin.pin_ratio
#print axioms Spin.pinned_cross
#print axioms Spin.pinned_log_cross
