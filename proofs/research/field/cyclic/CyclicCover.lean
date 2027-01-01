import CyclicLinks

/-! Deterministic local tests on a cyclic link profile. Failure of all free
cuts forces every successful local test to spend one unit of a long link.
Each pair (end,offset) is spent at most once, even across the seam. -/
noncomputable section
open Finset Real
open scoped Classical
namespace IsingCyclic
variable {M : ℕ} [NeZero M]

def localTest (R : ℕ) (t i j : Fin M) : ℝ :=
  if (i-t).val < R ∧ (i-t).val < j.val then 0 else 1

def succeeds (R : ℕ) (s : Links M) (t : Fin M) :=
  ∀ i : Fin M, (i-t).val < R → (s i).val ≤ (i-t).val

def cost (R : ℕ) (j : Fin M) : ℝ := if R < j.val then j.val else 0

def crosses (R : ℕ) (s : Links M) (t i : Fin M) : Prop :=
  R ≤ (i-t).val ∧ (i-t).val < (s i).val

omit [NeZero M] in
theorem tested (R : ℕ) (s : Links M) (t : Fin M) :
    ∏ i, localTest R t i (s i) = if succeeds R s t then 1 else 0 := by
  by_cases h : succeeds R s t
  · rw [ite_eq_left h]
    exact prod_eq_one (fun i _ => ite_eq_right fun hh => (h i hh.1).not_gt hh.2)
  · rw [ite_eq_right h]
    unfold succeeds at h
    push Not at h
    obtain ⟨i,hi,hj⟩ := h
    exact prod_eq_zero (mem_univ i) (ite_eq_left ⟨hi,hj⟩)

theorem needs_link {s : Links M} (hn : cuts s = ∅) {t : Fin M} {R : ℕ}
    (ht : succeeds R s t) : ∃ i, crosses R s t i := by
  have h : t ∉ cuts s := by rw [hn]; simp
  simp only [cuts,mem_filter,mem_univ,true_and] at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  refine ⟨t+j, ?_⟩
  simp only [crosses,add_sub_cancel_left]
  have h' := ht (t+j)
  rw [add_sub_cancel_left] at h'
  omega

theorem reach (R : ℕ) (s : Links M) (T : Finset (Fin M)) (i : Fin M) :
    ∑ t ∈ T, (if crosses R s t i then (1:ℝ) else 0) ≤ cost R (s i) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  unfold cost
  split
  · rename_i h
    have hcard : #{t ∈ T | crosses R s t i} ≤ #(range (s i).val) := by
      refine card_le_card_of_injOn (fun t => (i-t).val) (fun t ht => ?_) (fun t _ u _ e => ?_)
      · exact mem_range.mpr (mem_filter.mp ht).2.2
      · have : i-t = i-u := Fin.ext e
        exact sub_right_inj.mp this
    rw [card_range] at hcard
    exact_mod_cast hcard
  · rename_i h
    have hempty : {t ∈ T | crosses R s t i} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t ht
      have u := (mem_filter.mp ht).2
      exact h (u.1.trans_lt u.2)
    simp [hempty]

theorem cover_cost (R : ℕ) {s : Links M} (hn : cuts s = ∅) (T : Finset (Fin M)) :
    ∑ t ∈ T, (if succeeds R s t then (1:ℝ) else 0) ≤ ∑ i, cost R (s i) := by
  calc
    _ ≤ ∑ t ∈ T, ∑ i, if crosses R s t i then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro t _
      have hp i (_ : i ∈ univ) : 0 ≤ if crosses R s t i then (1:ℝ) else 0 := by split <;> simp
      split
      · rename_i ht
        obtain ⟨i,hi⟩ := needs_link hn ht
        have h := single_le_sum hp (mem_univ i)
        rwa [ite_eq_left hi] at h
      · exact sum_nonneg hp
    _ ≤ _ := by rw [sum_comm]; exact sum_le_sum fun i _ => reach R s T i

theorem cover_penalty (R : ℕ) (s : Links M) (T : Finset (Fin M)) {a : ℝ} (ha : 0 ≤ a) :
    (if cuts s = ∅ then (1:ℝ) else 0) ≤
      (∏ i, exp (a*cost R (s i))) *
      ∏ t ∈ T, (1-(1-exp (-a))* ∏ i, localTest R t i (s i)) := by
  have aux (t : Fin M) :
      (1-(1-exp (-a))* ∏ i, localTest R t i (s i)) =
      exp (-a*(if succeeds R s t then (1:ℝ) else 0)) := by
    rw [tested]
    split <;> simp
  simp_rw [aux]
  rw [← exp_sum,← exp_sum,← exp_add,← mul_sum,← mul_sum]
  split
  · rename_i h
    exact one_le_exp_iff.mpr (by linarith only [mul_le_mul_of_nonneg_left (cover_cost R h T) ha])
  · exact (exp_pos _).le

end IsingCyclic
#print axioms IsingCyclic.tested
#print axioms IsingCyclic.needs_link
#print axioms IsingCyclic.reach
#print axioms IsingCyclic.cover_cost
#print axioms IsingCyclic.cover_penalty
