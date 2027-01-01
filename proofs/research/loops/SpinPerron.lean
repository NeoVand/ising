import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Topology Finset
noncomputable section
namespace Spin

/-! # Positive transfer matrices

The powers started from the free terminal weight 1 converge after
normalization at one reference state. Everything here is at fixed width. -/

variable {α : Type} [Fintype α]

def evolve (W : α → α → ℝ) (h : α → ℝ) (x : α) := ∑ y, W x y * h y
def walk (W : α → α → ℝ) : ℕ → α → ℝ
  | 0 => fun _ => 1
  | k+1 => evolve W (walk W k)

def kernel (W : α → α → ℝ) (h : α → ℝ) (x y : α) :=
  W x y * h y / evolve W h x

structure Positive (W : α → α → ℝ) where
  pos : ∀ x y, 0 < W x y
  c : ℝ
  cpos : 0 < c
  cmax : c ≤ 1
  compare : ∀ x y t, c * W x t ≤ W y t

variable {W : α → α → ℝ} (H : Positive W)

theorem comparable (o : α) (hw : ∀ x y, 0 < W x y) : Nonempty (Positive W) := by
  let _ : Nonempty α := ⟨o⟩
  obtain ⟨i,_,hi⟩ := exists_min_image (univ : Finset (α × α)) (fun x => W x.1 x.2)
    univ_nonempty
  obtain ⟨j,_,hj⟩ := exists_max_image (univ : Finset (α × α)) (fun x => W x.1 x.2)
    univ_nonempty
  refine ⟨⟨hw, W i.1 i.2 / W j.1 j.2, div_pos (hw _ _) (hw _ _),
    (div_le_one (hw _ _)).mpr (hj i (mem_univ _)), ?_⟩⟩
  intro x y t
  have hh : W x t ≤ W j.1 j.2 := hj (x,t) (mem_univ _)
  refine (mul_le_mul_of_nonneg_left hh (div_pos (hw i.1 i.2) (hw _ _)).le).trans ?_
  rw [div_mul_cancel₀ _ (hw _ _).ne']
  exact hi (y,t) (mem_univ _)

include H

theorem evolve_pos {h : α → ℝ} (hh : ∀ x, 0 < h x) (x : α) :
    0 < evolve W h x :=
  sum_pos (fun y _ => mul_pos (H.pos x y) (hh y)) ⟨x, mem_univ x⟩

theorem walk_pos (k : ℕ) (x : α) : 0 < walk W k x := by
  induction k generalizing x with
  | zero => exact zero_lt_one
  | succ k ih => exact evolve_pos H ih x

theorem evolve_cmp {h : α → ℝ} (hh : ∀ x, 0 < h x) (x y : α) :
    H.c * evolve W h x ≤ evolve W h y := by
  unfold evolve
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (H.compare x y t) (hh t).le

theorem walk_cmp (k : ℕ) (x y : α) : H.c * walk W k x ≤ walk W k y := by
  cases k with
  | zero => simpa only [walk, mul_one] using H.cmax
  | succ k => exact evolve_cmp H (walk_pos H k) x y

theorem kernel_pos {h : α → ℝ} (hh : ∀ x, 0 < h x) (x t : α) :
    0 < kernel W h x t :=
  div_pos (mul_pos (H.pos _ _) (hh _)) (evolve_pos H hh _)

theorem kernel_one {h : α → ℝ} (hh : ∀ x, 0 < h x) (x : α) :
    ∑ t, kernel W h x t = 1 := by
  simp only [kernel, div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ (evolve_pos H hh x).ne'

theorem kernel_cmp {h : α → ℝ} (hh : ∀ x, 0 < h x) (x y t : α) :
    H.c^2 * kernel W h x t ≤ kernel W h y t := by
  unfold kernel
  rw [← mul_div_assoc, div_le_div_iff₀ (evolve_pos H hh _) (evolve_pos H hh _)]
  calc
    _ = H.c * W x t * h t * (H.c * evolve W h y) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (H.compare x y t) (hh _).le)
      (evolve_cmp H hh y x) (mul_nonneg H.cpos.le (evolve_pos H hh _).le)
      (mul_pos (H.pos _ _) (hh _)).le

def ratio (W : α → α → ℝ) (k : ℕ) (x : α) := walk W (k+1) x / walk W k x

theorem ratio_next (k : ℕ) (x : α) :
    ratio W (k+1) x = ∑ y, kernel W (walk W k) x y * ratio W k y := by
  change (∑ t, W x t * walk W (k+1) t) / evolve W (walk W k) x = _
  rw [div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  unfold kernel ratio
  have ht := walk_pos H k y
  have he := evolve_pos H (walk_pos H k) x
  field_simp

theorem ratio_floor (k : ℕ) {a : ℝ} (ha : ∀ x, a ≤ ratio W 0 x) (x : α) :
    a ≤ ratio W k x := by
  induction k generalizing x with
  | zero => exact ha x
  | succ k ih =>
    rw [ratio_next H]
    conv_lhs => rw [← one_mul a, ← kernel_one H (walk_pos H k) x, sum_mul]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y)
      (kernel_pos H (walk_pos H _) _ _).le

theorem ratio_drift {k : ℕ} {D : ℝ}
    (hd : ∀ x y, ratio W k x - ratio W k y ≤ D) (x y : α) :
    ratio W (k+1) x - ratio W (k+1) y ≤ (1-H.c^2)*D := by
  let P := kernel W (walk W k)
  let r := ratio W (k+1) y
  have hp (t : α) : ∑ i, P t i = 1 := kernel_one H (walk_pos H k) t
  have hmean (t : α) : (∑ i, P t i * ratio W k i) = ratio W (k+1) t :=
    (ratio_next H k t).symm
  have h (i : α) : ratio W k i - r ≤ D := by
    have hx := sum_le_sum (s := univ) (fun j _ =>
      mul_le_mul_of_nonneg_left (hd i j) (show 0 ≤ P y j from
        (kernel_pos H (walk_pos H _) _ _).le))
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp, hmean, one_mul] at hx
    exact hx
  have hh := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (sub_nonneg.mpr (kernel_cmp H (walk_pos H k) y x i))
  change (∑ i, (P x i - H.c^2 * P y i) * (ratio W k i-r)) ≤
    ∑ i, (P x i - H.c^2 * P y i) * D at hh
  simp only [sub_mul, mul_sub, mul_assoc, sum_sub_distrib, ← sum_mul, ← mul_sum,
    hp, hmean, one_mul] at hh
  unfold r at hh
  linarith only [hh]

theorem ratio_bound (k : ℕ) {D : ℝ} (h : ∀ x y, ratio W 0 x - ratio W 0 y ≤ D)
    (x y : α) : |ratio W k x - ratio W k y| ≤ D * (1-H.c^2)^k := by
  have ht (m : ℕ) (i j : α) : ratio W m i - ratio W m j ≤ D * (1-H.c^2)^m := by
    induction m generalizing i j with
    | zero => simpa only [pow_zero, mul_one] using h i j
    | succ k ih => exact (ratio_drift H ih i j).trans_eq (by rw [pow_succ]; ring)
  exact abs_sub_le_iff.mpr ⟨ht k x y, ht k y x⟩

def anchored (W : α → α → ℝ) (o : α) (k : ℕ) (x : α) :=
  walk W k x / walk W k o

theorem anchored_bounds (o : α) (k : ℕ) (x : α) :
    H.c ≤ anchored W o k x ∧ anchored W o k x ≤ 1/H.c := by
  unfold anchored
  exact ⟨(le_div_iff₀ (walk_pos H _ _)).mpr (walk_cmp H _ _ _),
    (div_le_div_iff₀ (walk_pos H _ _) H.cpos).mpr
      (by rw [one_mul, mul_comm]; exact walk_cmp H _ _ _)⟩

theorem anchored_converges (o x : α) :
    ∃ a, Tendsto (fun k => anchored W o k x) atTop (𝓝 a) := by
  let _ : Nonempty α := ⟨o⟩
  obtain ⟨i,_,hi⟩ := exists_min_image univ (ratio W 0) univ_nonempty
  obtain ⟨j,_,hj⟩ := exists_max_image univ (ratio W 0) univ_nonempty
  have hr (k : ℕ) (t : α) : 0 < ratio W k t := div_pos (walk_pos H _ _) (walk_pos H _ _)
  have hd (s t : α) : ratio W 0 s - ratio W 0 t ≤ ratio W 0 j :=
    (sub_le_self _ (hr _ _).le).trans (hj s (mem_univ s))
  have hc : 1-H.c^2 < 1 := sub_lt_self _ (pow_pos H.cpos _)
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_le_geometric _ ((1/H.c)/(ratio W 0 i) * ratio W 0 j) hc
  intro k
  have ht := ratio_floor H k (fun t => hi t (mem_univ _)) o
  have he : anchored W o k x - anchored W o (k+1) x =
      anchored W o k x / ratio W k o * (ratio W k o - ratio W k x) := by
    unfold anchored ratio
    have hh := walk_pos H k o
    have hh' := walk_pos H k x
    have hh'' := walk_pos H (k+1) o
    field_simp
  have hx := anchored_bounds H o k x
  have ht' := H.cpos.trans_le hx.1
  rw [Real.dist_eq, he, abs_mul, abs_of_pos (div_pos ht' (hr _ _)), mul_assoc]
  exact mul_le_mul (div_le_div₀ (ht'.le.trans hx.2) hx.2 (hr _ _) ht)
    (ratio_bound H k hd o x) (abs_nonneg _) (div_pos (div_pos zero_lt_one H.cpos) (hr _ _)).le

omit H in
theorem evolve_limit {f : ℕ → α → ℝ} {v : α → ℝ}
    (hf : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (v i))) (W : α → α → ℝ) (x : α) :
    Tendsto (fun n => evolve W (f n) x) atTop (𝓝 (evolve W v x)) :=
  tendsto_finsetSum _ fun i _ => (hf i).const_mul _

omit H in
theorem evolve_anchor (o : α) (k : ℕ) (x : α) :
    evolve W (anchored W o k) x = walk W (k+1) x / walk W k o := by
  simp only [evolve, anchored, walk, div_eq_mul_inv, ← mul_assoc, ← sum_mul]

/-- A positive eigenfunction obtained from the actual partition sums.
The positivity and all convergence statements are at fixed width. -/
theorem perron (o : α) :
    ∃ v : α → ℝ, (∀ i, 0 < v i) ∧ v o = 1 ∧
      (∀ i, evolve W v i = evolve W v o * v i) ∧
      (∀ i, Tendsto (fun n => anchored W o n i) atTop (𝓝 (v i))) := by
  choose v hv using anchored_converges H o
  have hp (x : α) : 0 < v x := H.cpos.trans_le (ge_of_tendsto (hv x)
    (.of_forall fun n => (anchored_bounds H o n x).1))
  have hu : v o = 1 := by
    apply tendsto_nhds_unique_of_eventuallyEq (hv o) tendsto_const_nhds
    exact .of_forall fun n => div_self (walk_pos H n o).ne'
  refine ⟨v, hp, hu, ?_, hv⟩
  intro x
  have ht := (evolve_limit hv W x).div (evolve_limit hv W o) (evolve_pos H hp o).ne'
  have hx : evolve W v x / evolve W v o = v x := by
    apply tendsto_nhds_unique_of_eventuallyEq ht ((hv x).comp (tendsto_add_atTop_nat 1))
    refine .of_forall fun k => ?_
    change evolve W (anchored W o k) x / evolve W (anchored W o k) o =
      anchored W o (k+1) x
    rw [evolve_anchor, evolve_anchor]
    unfold anchored
    have h1 := walk_pos H k o
    have h2 := walk_pos H (k+1) o
    field_simp
  rw [mul_comm]
  exact (div_eq_iff (evolve_pos H hp o).ne').mp hx

theorem kernel_limit (o : α) {v : α → ℝ} (hp : ∀ i, 0 < v i)
    (hv : ∀ i, Tendsto (fun n => anchored W o n i) atTop (𝓝 (v i))) (x y : α) :
    Tendsto (fun n => kernel W (walk W n) x y) atTop (𝓝 (kernel W v x y)) := by
  have hh := ((hv y).const_mul (W x y)).div (evolve_limit hv W x) (evolve_pos H hp x).ne'
  refine hh.congr' (.of_forall fun n => ?_)
  change W x y * anchored W o n y / evolve W (anchored W o n) x =
    W x y * walk W n y / walk W (n+1) x
  rw [evolve_anchor]
  unfold anchored
  have h1 := walk_pos H n o
  have h2 := walk_pos H (n+1) x
  field_simp

end Spin

#print axioms Spin.comparable
#print axioms Spin.evolve_pos
#print axioms Spin.walk_pos
#print axioms Spin.evolve_cmp
#print axioms Spin.walk_cmp
#print axioms Spin.kernel_pos
#print axioms Spin.kernel_one
#print axioms Spin.kernel_cmp
#print axioms Spin.ratio_next
#print axioms Spin.ratio_floor
#print axioms Spin.ratio_drift
#print axioms Spin.ratio_bound
#print axioms Spin.anchored_bounds
#print axioms Spin.anchored_converges
#print axioms Spin.evolve_limit
#print axioms Spin.evolve_anchor
#print axioms Spin.perron
#print axioms Spin.kernel_limit
