import CyclicMeasure

/-! Uniform exponential suppression of cyclic link patterns without any
free cut. The constants depend only on the one-site tail parameters. -/
noncomputable section
namespace IsingCyclic
open Real Finset Filter Topology
open scoped Classical
variable {M : ℕ} [NeZero M] {a D r : ℝ}
variable {q : Fin M → Fin M → ℝ} {u : Fin M → ℝ}

def save (D a r : ℝ) := (1 - exp (-a))*credit D r

theorem save_pos (D r : ℝ) (ha : 0 < a) : 0 < save D a r :=
  mul_pos (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))) (exp_pos _)

theorem Tail.moment_bound (H : Tail q u D a r) {R : ℕ} (hR : 0 < R) :
    moment (tilt q R a) (localTest R) (tiles M R) (1-exp (-a)) ≤
      exp ((M:ℝ)*(scale D r*r^R) - ((M/R:ℕ):ℝ)*save D a r) * ∏ i, u i := by
  let U := localRatio q R a
  have hu : ∀ t ∈ tiles M R, ∀ i, ∑ j, tilt q R a i j * localTest R t i j =
      (∑ j, tilt q R a i j)*U t i := by
    intro t _ i
    rw [show (∑ j, tilt q R a i j) = Z q R a i by rfl]
    exact (mul_div_cancel₀ _ (H.zpos R i).ne').symm
  rw [disjoint_moment _ _ _ _ U hu (fun t _ i => H.ratio_one R t i) (tile_disjoint hR)]
  have ha : 0 ≤ 1-exp (-a) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith [H.ha]))
  have hprod (t : Fin M) : ∏ i, U t i ≤ 1 :=
    prod_le_one₀ (fun i _ => (exp_pos _).le.trans (H.ratio_ge R t i)) (fun i _ => H.ratio_le R t i)
  have hp (t : Fin M) : 0 ≤ 1 - (1-exp (-a))* ∏ i, U t i := by
    have h := mul_le_mul_of_nonneg_left (hprod t) ha
    linarith [exp_pos (-a)]
  calc
    _ ≤ (∏ i, (exp (scale D r*r^R)*u i)) *
        ∏ _t ∈ tiles M R, exp (-save D a r) := by
      refine mul_le_mul (prod_le_prod₀ (fun i _ => (H.zpos R i).le)
        (fun i _ => H.zupper R i)) ?_ (prod_nonneg fun t _ => hp t)
        (prod_nonneg fun i _ => mul_nonneg (exp_pos _).le (H.hu i).le)
      refine prod_le_prod₀ (fun t _ => hp t) (fun t _ => ?_)
      apply le_trans _ (one_sub_le_exp_neg (save D a r))
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left (H.test_mass R t) ha) _
    _ = _ := by
      rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_const,tiles_size hR,
        ← exp_nat_mul,← exp_nat_mul, mul_right_comm,← exp_add]
      simp [sub_eq_add_neg]

theorem Tail.bound (H : Tail q u D a r) {R : ℕ} (hR : 0 < R) :
    ∑ s : Links M, (if cuts s = ∅ then ∏ i, q i (s i) else 0) ≤
      exp ((M:ℝ)*(scale D r*r^R) - ((M/R:ℕ):ℝ)*save D a r) * ∏ i, u i :=
  (penalty_sum H.hq R H.ha.le).trans (H.moment_bound hR)

theorem budget_exists (D : ℝ) (ha : 0 < a) (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ R : ℕ, 0 < R ∧ (R:ℝ)*(scale D r*r^R) ≤ save D a r/2 := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)*(scale D r*r^n)) atTop (𝓝 0) := by
    have t := (tendsto_pow_const_mul_const_pow_of_lt_one 1 hr hr').const_mul (scale D r)
    simp only [pow_one,mul_zero] at t
    exact t.congr' (Eventually.of_forall fun n => by ring)
  exact ((eventually_gt_atTop (0:ℕ)).and
    (h.eventually (ge_mem_nhds (half_pos (save_pos D r ha))))).exists

theorem round_budget {R M : ℕ} {e c : ℝ} (hR : 0 < R) (hc : 0 < c)
    (he : (R:ℝ)*e ≤ c/2) :
    (M:ℝ)*e - ((M/R:ℕ):ℝ)*c ≤ c - (c/(2*R))*M := by
  have h : (M:ℝ) ≤ (((M/R:ℕ):ℝ)+1)*R := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hR).mp (Nat.lt_succ_self (M/R)) |>.le
  have hR' : 0 < (R:ℝ) := by exact_mod_cast hR
  apply le_of_mul_le_mul_left _ hR'
  have eq : (R:ℝ)*(c/(2*R)*M) = c/2*M := by field_simp
  rw [mul_sub (R:ℝ) c _,eq]
  linarith only [mul_le_mul_of_nonneg_left h hc.le, mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ M)]

/-- Avoidance of every cyclic cut is exponentially small, uniformly
over all lengths and all families of link weights obeying the same tail. -/
theorem exponential (D : ℝ) (ha : 0 < a) (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (M : ℕ) [NeZero M] (q : Fin M → Fin M → ℝ) (u : Fin M → ℝ),
    Tail q u D a r →
    ∑ s : Links M, (if cuts s = ∅ then ∏ i, q i (s i) else 0) ≤
    exp (save D a r - c*M) * ∏ i, u i := by
  obtain ⟨R,hR,he⟩ := budget_exists D ha hr hr'
  have hc := save_pos D r ha
  refine ⟨save D a r/(2*R),by positivity,?_⟩
  intro M _ q u H
  exact (H.bound hR).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (round_budget hR hc he)) (prod_nonneg fun i _ => (H.hu i).le))

end IsingCyclic
#print axioms IsingCyclic.save_pos
#print axioms IsingCyclic.Tail.moment_bound
#print axioms IsingCyclic.Tail.bound
#print axioms IsingCyclic.budget_exists
#print axioms IsingCyclic.round_budget
#print axioms IsingCyclic.exponential
