import FieldBand

/-! A finite mixture of component-avoidance products, then a dyadic limit.
Conditional independence of the ghost edges is used before entering this file. -/
noncomputable section
open Real Finset Filter Topology
namespace GhostTail

theorem product {ι : Type} (s : Finset ι) (p : ι → ℝ) {q : ℝ} {a : ℕ}
    (hq : 0 ≤ q) (hq' : q < 1) (hs : s.card ≤ a)
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ q) :
    (1-q)^a ≤ ∏ i ∈ s, (1-p i) ∧ ∏ i ∈ s, (1-p i) ≤ 1 := by
  have h : 0 < 1-q := sub_pos.mpr hq'
  have aux : (1-q)^s.card ≤ ∏ i ∈ s, (1-p i) ∧ ∏ i ∈ s, (1-p i) ≤ 1 := by
    classical
    clear hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      obtain ⟨h1,h2⟩ := ih (fun j hj => hp j (mem_insert_of_mem hj))
      obtain ⟨h3,h4⟩ := hp i (mem_insert_self i s)
      rw [card_insert_of_notMem hi,prod_insert hi,pow_succ']
      exact ⟨mul_le_mul (sub_le_sub_left h4 _) h1 (pow_nonneg h.le _) (by linarith),
        (mul_le_of_le_one_left ((pow_nonneg h.le _).trans h1) (by linarith : 1 - p i ≤ 1)).trans h2⟩
  exact ⟨(pow_le_pow_of_le_one h.le (by linarith) hs).trans aux.1,aux.2⟩

theorem mixture {ι κ : Type} (s : Finset ι) (w : ι → ℝ)
    (t : ι → Finset κ) (p : ι → κ → ℝ)
    {q : ℝ} {a : ℕ} (hq : 0 ≤ q) (hq' : q < 1)
    (hw : ∀ i ∈ s, 0 ≤ w i) (norm : ∑ i ∈ s, w i = 1)
    (hs : ∀ i ∈ s, (t i).card ≤ a)
    (hp : ∀ i ∈ s, ∀ j ∈ t i, 0 ≤ p i j ∧ p i j ≤ q) :
    let r := ∑ i ∈ s, w i * ∏ j ∈ t i, (1-p i j)
    (1-q)^a ≤ r ∧ r ≤ 1 := by
  have b i hi := product (t i) (p i) hq hq' (hs i hi) (hp i hi)
  constructor
  · calc
      _ = ∑ i ∈ s, w i * (1-q)^a := by rw [← sum_mul, norm, one_mul]
      _ ≤ _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (b i hi).1 (hw i hi)
  · apply le_trans _ norm.le
    exact sum_le_sum fun i hi => mul_le_of_le_one_right (hw i hi) (b i hi).2

theorem step {q x y L : ℝ} {a : ℕ}
    (hq : q < 1) (hL : 0 < L) (ha : 0 < (a : ℝ))
    (h : (1-q)^a ≤ exp (-(2*a*L*(x-y))) ∧ exp (-(2*a*L*(x-y))) ≤ 1) :
    0 ≤ x-y ∧ x-y ≤ -log (1-q)/(2*L) := by
  have pos : 0 < 1-q := by linarith
  have up := log_le_log (pow_pos pos a) h.1
  rw [log_pow, log_exp] at up
  have lo := exp_le_one_iff.mp h.2
  constructor
  · exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ 2*(a:ℝ)*L*(x-y)) (by positivity)
  · apply (le_div_iff₀ (by positivity : 0 < 2*L)).2
    apply le_of_mul_le_mul_left _ ha
    linarith

end GhostTail
#print axioms GhostTail.product
#print axioms GhostTail.mixture
#print axioms GhostTail.step
