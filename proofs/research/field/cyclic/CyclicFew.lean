import CyclicRare

/-! A tilted bound which simultaneously treats the linear single-block
event (at most the initial cut) and the cyclic no-cut event. -/
noncomputable section
namespace IsingCyclic
open Real Finset
open scoped Classical
variable {M : ℕ} [NeZero M] {a D r : ℝ}
variable {q : Fin M → Fin M → ℝ} {u : Fin M → ℝ}

theorem all_cost (R : ℕ) (s : Links M) (T : Finset (Fin M)) :
    ∑ t ∈ T, (if succeeds R s t then (1:ℝ) else 0) ≤
    (cuts s).card + ∑ i, cost R (s i) := by
  calc
    _ ≤ ∑ t ∈ T, ((if t ∈ cuts s then (1:ℝ) else 0) +
        ∑ i, if crosses R s t i then (1:ℝ) else 0) := by
      apply sum_le_sum
      intro t _
      have hp i (_ : i ∈ univ) : 0 ≤ if crosses R s t i then (1:ℝ) else 0 := by split <;> simp
      by_cases h : t ∈ cuts s
      · rw [ite_eq_left h]
        have h0 := sum_nonneg hp
        split <;> linarith
      rw [ite_eq_right h,zero_add]
      split
      · rename_i ht
        simp only [cuts,mem_filter,mem_univ,true_and] at h
        push Not at h
        obtain ⟨j,hj⟩ := h
        have hi : crosses R s t (t+j) := by
          simp only [crosses,add_sub_cancel_left]
          have h' := ht (t+j)
          rw [add_sub_cancel_left] at h'
          omega
        have h' := single_le_sum hp (mem_univ (t+j))
        rwa [ite_eq_left hi] at h'
      · exact sum_nonneg hp
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      apply add_le_add
      · exact_mod_cast card_le_card (show {t ∈ T | t ∈ cuts s} ⊆ cuts s from
          fun _ ht => (mem_filter.mp ht).2)
      · rw [sum_comm]
        exact sum_le_sum fun i _ => reach R s T i

theorem all_penalty (R : ℕ) (s : Links M) (T : Finset (Fin M)) (ha : 0 ≤ a) :
    exp (-a*(cuts s).card) ≤
      (∏ i, exp (a*cost R (s i))) *
      ∏ t ∈ T, (1-(1-exp (-a))* ∏ i, localTest R t i (s i)) := by
  have aux (t : Fin M) :
      (1-(1-exp (-a))* ∏ i, localTest R t i (s i)) =
      exp (-a*(if succeeds R s t then (1:ℝ) else 0)) := by
    rw [tested]
    split <;> simp
  simp_rw [aux]
  rw [← exp_sum,← exp_sum,← exp_add,← mul_sum,← mul_sum]
  exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left (all_cost R s T) ha])

theorem Tail.few (H : Tail q u D a r) {R : ℕ} (hR : 0 < R) (b : ℕ) :
    ∑ s : Links M, (if (cuts s).card ≤ b then ∏ i, q i (s i) else 0) ≤
      exp (a*b + ((M:ℝ)*(scale D r*r^R) - ((M/R:ℕ):ℝ)*save D a r)) * ∏ i, u i := by
  rw [exp_add,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (H.moment_bound hR) (exp_pos _).le)
  rw [moment, mul_sum]
  apply sum_le_sum
  intro s _
  have hp : 0 ≤ ∏ i, q i (s i) := prod_nonneg (fun i _ => H.hq i _)
  unfold tilt
  rw [prod_mul_distrib, mul_assoc (∏ i, q i (s i))]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (all_penalty R s (tiles M R) H.ha.le) hp) (exp_pos (a*b)).le)
  · rw [mul_left_comm,← exp_add]
    split
    · rename_i hs
      have hl : (0:ℝ) ≤ a*b + -a*(cuts s).card := by
        rw [neg_mul,← sub_eq_add_neg,← mul_sub]
        exact mul_nonneg H.ha.le (sub_nonneg.mpr (by exact_mod_cast hs))
      exact le_mul_of_one_le_right hp (one_le_exp_iff.mpr hl)
    · exact mul_nonneg hp (exp_pos _).le



theorem few_exponential (D : ℝ) (ha : 0 < a) (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (M : ℕ) [NeZero M] (q : Fin M → Fin M → ℝ) (u : Fin M → ℝ),
    Tail q u D a r → ∀ b : ℕ,
    ∑ s : Links M, (if (cuts s).card ≤ b then ∏ i, q i (s i) else 0) ≤
    exp (a*b + (save D a r - c*M)) * ∏ i, u i := by
  obtain ⟨R,hR,he⟩ := budget_exists D ha hr hr'
  have hc := save_pos D r ha
  refine ⟨save D a r/(2*R),by positivity,?_⟩
  intro M _ q u H b
  exact (H.few hR b).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (add_le_add le_rfl (round_budget hR hc he)))
    (prod_nonneg fun i _ => (H.hu i).le))

end IsingCyclic
#print axioms IsingCyclic.all_cost
#print axioms IsingCyclic.all_penalty
#print axioms IsingCyclic.Tail.few
#print axioms IsingCyclic.few_exponential

