import MassConditional
open Finset
noncomputable section
namespace Spin

/-! # A uniform lower influence bound for each edge -/

variable {T : Type} [DecidableEq T] {p u z : ℝ}

theorem budget_cap (hr : Regime p u z) :
    (1-p)*(1 + z*radius u) ≤ 6/5 := by
  have hb := hr.budget
  rw [small_formula] at hb
  linarith

theorem odds_cap (G : Net T) (hu : 0 ≤ u) (hz : 0 < z) (i : T) (A : Finset T) :
    odds G u z i A ≤ z*radius u := by
  have hc : #(G.adj i ∩ A) ≤ 7 :=
    (card_le_card inter_subset_left).trans ((G.degree i).trans (by decide))
  unfold odds radius
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ (by linarith : 1 ≤ 1+u) hc).trans
    (pow_le_pow_left₀ (by positivity) (by linarith) _)) hz.le

theorem heat_mono (G : Net T) (hu : 0 ≤ u) (hz : 0 < z) (i : T) :
    Monotone (heat G u z i) := by
  intro A B h
  have ha := odds_pos G hu hz i A
  have hb := odds_pos G hu hz i B
  unfold heat
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [odds_mono G hu hz i h]

theorem heat_jump (G : Net T) (hr : Regime p u z) {i j : T}
    (hj : j ∈ G.adj i) {A : Finset T} (ha : j ∉ A) :
    lead p u z / 2 ≤ heat G u z i (insert j A) - heat G u z i A := by
  let a := odds G u z i A
  let b := odds G u z i (insert j A)
  have hu := hr.interaction
  have hz := hr.occupied
  have ha0 : 0 < a := odds_pos G hu.le hz i A
  have hb0 : 0 < b := odds_pos G hu.le hz i _
  have hp := sub_nonneg.mpr hr.prob
  have hba : b = a*(1+u) := by
    have he : G.adj i ∩ insert j A = insert j (G.adj i ∩ A) := by
      ext t
      by_cases ht : t = j
      · simp [ht,hj]
      · simp [ht]
    unfold a b odds
    rw [he,card_insert_of_notMem (by simp [ha]),pow_succ,mul_assoc]
  have hsmall (S : Finset T) : (1-p)*(1+odds G u z i S) ≤ 6/5 :=
    (mul_le_mul_of_nonneg_left (add_le_add_right (odds_cap G hu.le hz i S) 1) hp).trans
      (budget_cap hr)
  have ha1 : (1-p)*(1+a) ≤ 6/5 := hsmall A
  have hb1 : (1-p)*(1+b) ≤ 6/5 := hsmall _
  have hprod : (1-p)*(1+a)*((1-p)*(1+b)) ≤ 2 :=
    (mul_le_mul ha1 hb1 (by positivity) (by norm_num)).trans (by norm_num)
  have hz' : z ≤ a := le_mul_of_one_le_right hz.le (one_le_pow₀ (by linarith : 1 ≤ 1+u))
  change _ ≤ b/(1+b) - a/(1+a)
  rw [div_sub_div _ _ (by positivity) (by positivity),le_div_iff₀ (by positivity)]
  unfold lead
  linarith only [hba,mul_le_mul_of_nonneg_right hz' hu.le,
    mul_le_mul_of_nonneg_right hprod (mul_pos hz hu).le]

theorem residual_mono (G : Net T) (hr : Regime p u z) {i j : T} (hj : j ∈ G.adj i) :
    Monotone (fun A => heat G u z i A - lead p u z / 2 * single j A) := by
  intro A B h
  have atB := heat_mono G hr.interaction.le hr.occupied i h
  by_cases ha : j ∈ A
  · simpa [single,hit,ha,h ha] using atB
  by_cases hb : j ∈ B
  · have ht := heat_mono G hr.interaction.le hr.occupied i (insert_subset hb h)
    simp [single,hit,ha,hb]
    linarith [heat_jump G hr hj ha]
  simpa [single,hit,ha,hb] using atB

theorem cov_step (G : Net T) (hr : Regime p u z) {i j o : T} {s : Finset T}
    (hi : i ∈ s) (hj : j ∈ G.adj i) (ho : o ≠ i) :
    lead p u z / 2 * cov s (gas G u z) (single o) (single j) ≤
      cov s (gas G u z) (single o) (single i) := by
  let W := gas G u z
  let b := lead p u z / 2
  let F := heat G u z i
  let H : Fn T := F - b • single j
  have hu := hr.interaction.le
  have hz := hr.occupied
  have hm : Monotone H := residual_mono G hr hj
  have h0 : 0 ≤ H := by
    intro A
    refine le_trans (b := H ∅) ?_ (hm (empty_subset _))
    have ht := odds_pos G hu hz i ∅
    simp [H,F,heat,single,hit]
    positivity
  have hf : Monotone (single o) := by
    intro A B h
    by_cases ho : o ∈ A
    · simp [single,hit,ho,h ho]
    simp [single,hit,ho]
    split <;> norm_num
  have hfk := box_fkg G hu hz (Subset.refl s) hf hm (by
    intro A; change 0 ≤ single o A; unfold single hit; split <;> norm_num) h0
  have h1 : raw s W (single o * single i) = raw s W (single o * F) :=
    heat_identity G hu hz hi _ (by intro A _; simp [single,hit,ho])
  have h2 : raw s W (single i) = raw s W F := by
    have h := heat_identity G hu hz hi (1 : Fn T) (fun _ _ => rfl)
    simpa only [one_mul] using h
  have hu1 : raw s W H = raw s W F - b * raw s W (single j) := by
    simp only [raw,H,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,sum_sub_distrib,mul_sum]
    congr 1
    exact sum_congr rfl fun A _ => by ring
  have hu2 : raw s W (single o * H) =
      raw s W (single o * F) - b * raw s W (single o * single j) := by
    simp only [raw,H,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,
      sum_sub_distrib,mul_sum]
    congr 1
    exact sum_congr rfl fun A _ => by ring
  change b * cov s W _ _ ≤ cov s W _ _
  change mean s W _ * mean s W H ≤ mean s W (single o * H) at hfk
  unfold cov mean at *
  rw [h1,h2]
  rw [hu1,hu2] at hfk
  simp only [div_eq_mul_inv] at hfk ⊢
  linarith only [hfk]

end Spin

#print axioms Spin.budget_cap
#print axioms Spin.odds_cap
#print axioms Spin.heat_mono
#print axioms Spin.heat_jump
#print axioms Spin.residual_mono
#print axioms Spin.cov_step
