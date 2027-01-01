import MassBulk
open Finset Filter
noncomputable section
namespace Spin

/-! # Decay from a one-site upper influence bound -/

variable {T : Type} [DecidableEq T] {p u z : ℝ}

theorem heat_step_cap (hr : Regime p u z) {k : ℕ} (hk : k ≤ 6) :
    let a := z*(1+u)^k
    let b := z*(1+u)^(k+1)
    b/(1+b) - a/(1+a) ≤ 1/20 := by
  let a := z*(1+u)^k
  let b := z*(1+u)^(k+1)
  let B := (1-p)*z
  have hz := hr.occupied
  have hu := hr.interaction
  have hs := hr.budget
  have hl : p ≤ B := hr.lower
  have hb0 := hr.nonneg.trans hl
  have hbump := bump_pos hu.le
  change B-p+B*bump u+4*(B*u)*(1+bump u) ≤ 1/5 at hs
  have h1 : B*u*(1+4*u)^6 ≤ 1/20 := by
    have hh : B*u*(1+bump u) ≤ 1/20 := by linarith [mul_nonneg hb0 hbump]
    simpa only [bump,add_sub_cancel] using hh
  have h2 : B*u*(1+u)^k ≤ 1/20 := by
    apply le_trans _ h1
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (pow_le_pow_right₀ (by linarith : 1 ≤ 1+u) hk).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have h3 : a*u ≤ (1/20)*(1+z) := by
    have hv : z ≤ B*(1+z) := by unfold B at *; nlinarith
    unfold a
    linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ u*(1+u)^k by positivity),
      mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ 1+z)]
  have hp : z ≤ a := le_mul_of_one_le_right hz.le (one_le_pow₀ (by linarith : 1 ≤ 1+u))
  have hba : b = a*(1+u) := by unfold a b; rw [pow_succ,mul_assoc]
  have hq : 0 < b := by unfold b; positivity
  change b/(1+b) - a/(1+a) ≤ _
  rw [div_sub_div _ _ (by linarith) (by linarith),div_le_iff₀ (by nlinarith)]
  nlinarith

theorem heat_growth (hr : Regime p u z) {k l : ℕ} (hk : k ≤ l) (hl : l ≤ 6) :
    z*(1+u)^l/(1+z*(1+u)^l) - z*(1+u)^k/(1+z*(1+u)^k) ≤
      ((l:ℝ)-(k:ℝ))/20 := by
  induction l, hk using Nat.le_induction with
  | base => simp
  | succ m h ih =>
    have hv := heat_step_cap hr (show m ≤ 6 by omega)
    dsimp only at hv
    rw [Nat.cast_succ]
    linarith only [hv,ih (by omega)]

def degreeF (G : Net T) (i : T) : Fn T := ∑ j ∈ G.adj i, single j

theorem degreeF_apply (G : Net T) (i : T) (A : Finset T) :
    degreeF G i A = (#(G.adj i ∩ A) : ℝ) := by
  rw [degreeF,Finset.sum_apply,← filter_mem_eq_inter,card_filter]
  simp [single,hit]

def rebate (G : Net T) (u z : ℝ) (i : T) : Fn T :=
  1 + (1/20:ℝ) • degreeF G i - heat G u z i

theorem rebate_mono (G : Net T) (hr : Regime p u z) (i : T) :
    Monotone (rebate G u z i) := by
  intro A B h
  have hc : #(G.adj i ∩ A) ≤ #(G.adj i ∩ B) :=
    card_le_card (inter_subset_inter (Subset.refl _) h)
  have hk : #(G.adj i ∩ B) ≤ 6 := (card_le_card inter_subset_left).trans (G.degree _)
  simp only [rebate,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,degreeF_apply,Pi.one_apply,heat,odds]
  linarith only [heat_growth hr hc hk]

theorem rebate_pos (G : Net T) (hu : 0 ≤ u) (hz : 0 < z) (i : T) :
    0 ≤ rebate G u z i := by
  intro A
  have hh : heat G u z i A ≤ 1 := by
    have h := odds_pos G hu hz i A
    rw [heat,div_le_iff₀ (by positivity)]
    linarith
  change 0 ≤ _
  simp only [rebate,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,degreeF_apply,Pi.one_apply]
  linarith [(Nat.cast_nonneg #(G.adj i ∩ A) : (0:ℝ) ≤ _)]

def covRow (s : Finset T) (W f : Fn T) : Fn T →ₗ[ℝ] ℝ where
  toFun := cov s W f
  map_add' g h := by
    have ha (q r : Fn T) : raw s W (q+r) = raw s W q + raw s W r := by
      simp [raw,mul_add,sum_add_distrib]
    simp only [cov,mean,mul_add,ha,add_div]
    ring
  map_smul' c g := by
    have ha (r : Fn T) : raw s W (c • r) = c * raw s W r := by
      simp only [raw,Pi.smul_apply,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simp only [cov,mean,mul_smul_comm,ha,RingHom.id_apply,smul_eq_mul]
    ring

theorem finite_cov_contract (G : Net T) (hr : Regime p u z) {s : Finset T}
    {o i : T} (ho : o ≠ i) (hi : i ∈ s) :
    cov s (gas G u z) (single o) (single i) ≤
      (1/20:ℝ) * ∑ j ∈ G.adj i, cov s (gas G u z) (single o) (single j) := by
  have hu := hr.interaction.le
  have hz := hr.occupied
  let C := covRow s (gas G u z) (single o)
  have h1 : C 1 = 0 := by
    change cov s _ _ 1 = 0
    rw [cov,mul_one,mean_one G hu hz,mul_one,sub_self]
  have he : C (heat G u z i) = C (single i) := by
    change cov s _ _ (heat G u z i) = cov s _ _ (single i)
    have ha := heat_identity G hu hz hi (1 : Fn T) (fun _ _ => rfl)
    simp only [one_mul] at ha
    unfold cov mean
    rw [ha,heat_identity G hu hz hi (single o) (by intro A _; simp [single,hit,ho])]
  have hrb : 0 ≤ C (rebate G u z i) := by
    have hf0 : (0 : Fn T) ≤ single o := by
      intro A; change 0 ≤ hit {o} A; unfold hit; split <;> norm_num
    exact sub_nonneg.mpr (box_fkg G hu hz (Subset.refl s) (mono_hit _) (rebate_mono G hr i)
      hf0 (rebate_pos G hu hz i))
  rw [rebate,map_sub,map_add,h1,zero_add,he,map_smul,smul_eq_mul,degreeF,map_sum] at hrb
  exact sub_nonneg.mp hrb

theorem bulk_cov_contract (G : Net T) (hr : Regime p u z) {o i : T} (ho : o ≠ i) :
    bulkCov G u z o i ≤ (1/20:ℝ) * ∑ j ∈ G.adj i, bulkCov G u z o j := by
  have h := bulk_cov_limit G hr.interaction.le hr.occupied o
  refine le_of_tendsto_of_tendsto (h i)
    ((tendsto_finsetSum (G.adj i) fun j _ => h j).const_mul _) ?_
  filter_upwards [eventually_ge_atTop ({i} : Finset T)] with s hs
  exact finite_cov_contract G hr ho (singleton_subset_iff.mp hs)

theorem bulk_cov_le_diag (G : Net T) (hu : 0 ≤ u) (hz : 0 < z) (o i : T) :
    bulkCov G u z o i ≤ bulkCov G u z o o := by
  have h := bulk_cov_limit G hu hz o
  apply le_of_tendsto_of_tendsto (h i) (h o)
  filter_upwards with s
  let W := gas G u z
  let f := single o
  let g := single i
  have hp : mean s W f ≤ 1 := mean_le G hu hz s (fun A => by
    unfold f single hit; split <;> norm_num)
  have hm : mean s W (f*g) ≤ mean s W g := by
    refine div_le_div_of_nonneg_right (sum_le_sum fun A _ =>
      mul_le_mul_of_nonneg_left ?_ (gas_pos G hu hz _).le) (gas_sum_pos G hu hz s).le
    simp [f,g,single,hit]
    split_ifs <;> norm_num
  have hq : mean s W (f*g) ≤ mean s W f := by
    refine div_le_div_of_nonneg_right (sum_le_sum fun A _ =>
      mul_le_mul_of_nonneg_left ?_ (gas_pos G hu hz _).le) (gas_sum_pos G hu hz s).le
    simp [f,g,single,hit]
    split_ifs <;> norm_num
  have hf : 0 ≤ mean s W f := le_mean G hu hz s (fun A => by
    unfold f single hit; split <;> norm_num)
  have he : f*f = f := by funext A; simp [f,single,hit]
  change cov s W f g ≤ cov s W f f
  rw [cov,cov,he]
  linarith only [mul_le_mul_of_nonneg_left hm hf,mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hp)]

theorem bulk_decay (G : Net T) (hr : Regime p u z) (o : T)
    (r : T → ℕ) (h0 : r o = 0)
    (hs : ∀ i j, j ∈ G.adj i → r i ≤ r j + 1)
    (k : ℕ) (i : T) (hi : k ≤ r i) :
    bulkCov G u z o i ≤ (1/2:ℝ)^k * bulkCov G u z o o := by
  induction k generalizing i with
  | zero => simpa using bulk_cov_le_diag G hr.interaction.le hr.occupied o i
  | succ k ih =>
    let M := (1/2:ℝ)^k * bulkCov G u z o o
    have hm : 0 ≤ M := mul_nonneg (by positivity)
      (bulk_cov_pos G hr.interaction.le hr.occupied _).le
    have hb : (∑ j ∈ G.adj i, bulkCov G u z o j) ≤ (6:ℝ)*M := by
      refine (sum_le_sum (g := fun _ => M) fun j h => ih j (by have := hs i j h; omega)).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast G.degree i) hm
    refine (bulk_cov_contract G hr (o := o) (i := i) (by rintro rfl; omega)).trans ?_
    rw [pow_succ]
    unfold M at *
    linarith only [hb,hm]

end Spin

#print axioms Spin.heat_step_cap
#print axioms Spin.heat_growth
#print axioms Spin.degreeF_apply
#print axioms Spin.rebate_mono
#print axioms Spin.rebate_pos
#print axioms Spin.finite_cov_contract
#print axioms Spin.bulk_cov_contract
#print axioms Spin.bulk_cov_le_diag
#print axioms Spin.bulk_decay
