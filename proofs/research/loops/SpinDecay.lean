import SpinGram
open Finset IsingBand
noncomputable section
namespace Spin

/-! # Uniform loss of dependence on the initial layer

The quotient norm bounds the oscillation of every observable. The
factor for a single down-spin indicator is exactly one. -/

variable {T : Type} [DecidableEq T] [Fintype T]

omit [Fintype T] in
theorem hit_osc (A X Y : Finset T) : |hit A X - hit A Y| ≤ 1 := by
  by_cases hx : A ⊆ X <;> by_cases hy : A ⊆ Y <;> norm_num [hit, hx, hy]

theorem variation (f : Fn T) (X Y : Finset T) :
    4*|f X - f Y| ≤ ‖pack f‖ := by
  have hx (U : Finset T) : f U = ∑ A, coef f A * hit A U := by
    have ht := congrFun (synthesize f) U
    rw [Finset.sum_apply] at ht
    exact ht.symm
  let F (A : Finset T) := coef f A * (hit A X - hit A Y)
  have he : f X - f Y = ∑ A : Idx T, F A.1 := by
    rw [hx X, hx Y, ← sum_sub_distrib, ← sum_subtype (p := fun A : Finset T => A ≠ ∅)
      (univ.erase ∅) (by simp) F]
    rw [← sum_erase_add _ _ (mem_univ (∅ : Finset T))]
    simp only [F, mul_sub]
    have h : hit (∅ : Finset T) X = hit ∅ Y := by simp [hit]
    rw [h, sub_self, add_zero]
  rw [he, PiLp.norm_eq_of_L1]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (show (0:ℝ) ≤ 4 by norm_num)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hc : 4 ≤ cost i.1 := by
    have hh := card_pos.mpr (nonempty_iff_ne_empty.mpr i.2)
    exact (pow_one (4:ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) hh)
  unfold F
  rw [pack_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (cost_pos _),
    mul_comm (4:ℝ)]
  exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (hit_osc _ _ _))
    hc (by norm_num) (abs_nonneg _)

theorem rate_small {p u z : ℝ} (hr : Regime p u z) :
    0 < lead p u z + err p u z ∧ lead p u z + err p u z < 1/16 := by
  let b := (1-p)*z
  have hp : 0 ≤ p := hr.nonneg
  have hb : p ≤ b := hr.lower
  have hb0 : 0 ≤ b := hp.trans hb
  have hu := hr.interaction
  have hx := bump_pos hu.le
  have hs : b-p+b*bump u+4*(b*u)*(1+bump u) ≤ 1/5 := hr.budget
  have ht : b*u ≤ 1/20 := by
    linarith [mul_nonneg hb0 hx, mul_nonneg (mul_nonneg hb0 hu.le) hx]
  have he : lead p u z ≤ 1/20 :=
    (mul_le_of_le_one_right (mul_nonneg hb0 hu.le) (show 1-p ≤ 1 by linarith)).trans ht
  have ha : 0 ≤ err p u z := by unfold err; positivity
  constructor <;> linarith [hr.strict]

def expect (W : Finset T → Finset T → ℝ) (v : Fn T) : Fn T →ₗ[ℝ] Fn T where
  toFun := evolve (kernel W v)
  map_add' f g := by
    funext x
    simp only [evolve, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c f := by
    funext x
    simp only [evolve, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun y _ => by ring

theorem expect_pack {W : Finset T → Finset T → ℝ} {v : Fn T}
    (h1 : ∀ x, ∑ y, kernel W v x y = 1) (f : Fn T) :
    pack (expect W v f) = transition W v (pack f) := by
  have h (A : Finset T) : pack (expect W v (hit A)) = transition W v (pack (hit A)) := by
    by_cases ha : A = ∅
    · have hh : (hit ∅ : Fn T) = K 1 := by funext x; simp [hit,K]
      have hc : expect W v (K 1) = K 1 := by
        funext x
        change (∑ y, kernel W v x y * 1) = 1
        simp [h1]
      rw [ha,hh,hc,pack_K,map_zero]
    · let i : Idx T := ⟨A,ha⟩
      have hf : expect W v (hit A) = read W v i := by
        funext x
        exact sum_congr rfl fun y _ => mul_comm _ _
      rw [hf]
      exact (op_hit _ i).symm
  rw [← synthesize f, map_sum, map_sum, map_sum, map_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [map_smul, map_smul, h, map_smul, LinearMap.map_smul_of_tower]

theorem contract_step {A : Space T →ₗ[ℂ] Space T} {p u z : ℝ}
    (hr : Regime p u z) (H : Perturbs A (proj T p) (lead p u z) (err p u z))
    (x : Space T) : ‖A x‖ ≤ (lead p u z + err p u z)*‖x‖ := by
  have ht : 0 < lead p u z := by linarith [H.nonneg, hr.strict]
  have h := (norm_sub_norm_le _ _).trans (H.approx x)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h
  linarith only [h, mul_le_mul_of_nonneg_left (H.contract x) ht.le]

theorem decay {W : Finset T → Finset T → ℝ} {v : Fn T}
    (h1 : ∀ x, ∑ y, kernel W v x y = 1) {p u z : ℝ} (hr : Regime p u z)
    (H : Perturbs (transition W v) (proj T p) (lead p u z) (err p u z))
    (f : Fn T) (k : ℕ) :
    ‖pack ((expect W v)^[k] f)‖ ≤ (lead p u z + err p u z)^k * ‖pack f‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', expect_pack h1, pow_succ', mul_assoc]
    exact (contract_step hr H _).trans (mul_le_mul_of_nonneg_left ih (rate_small hr).1.le)

theorem spin_decay {W : Finset T → Finset T → ℝ} {v : Fn T}
    (h1 : ∀ x, ∑ y, kernel W v x y = 1) {p u z : ℝ} (hr : Regime p u z)
    (H : Perturbs (transition W v) (proj T p) (lead p u z) (err p u z))
    (i : T) (k : ℕ) (X Y : Finset T) :
    |((expect W v)^[k] (single i)) X - ((expect W v)^[k] (single i)) Y| ≤
      (lead p u z + err p u z)^k := by
  have he : ‖pack (single i)‖ ≤ 4 :=
    (pack_bound _).trans_eq (by simp [single,size_hit,cost])
  have hh := (variation _ X Y).trans (decay h1 hr H (single i) k)
  linarith only [hh, mul_le_mul_of_nonneg_left he (pow_nonneg (rate_small hr).1.le k)]

/-- A cylinder of any transverse area in the two explicit regions. -/
theorem ising_decay (n : ℕ) [NeZero n] (hn : 3 ≤ n) {κ h p : ℝ}
    (hr : Regime p (bond κ) (activity κ h)) :
    ∃ (w : Fn (Mom n)) (lam : ℝ), (∀ x, 0 < w x) ∧ 0 < lam ∧
      (∀ x, evolve (step (square n) κ h) w x = lam * w x) ∧
      (∀ x, ∑ y, kernel (step (square n) κ h) w x y = 1) ∧
      ∀ (i : Mom n) (k : ℕ) (X Y : Finset (Mom n)),
        |((expect (step (square n) κ h) w)^[k] (single i)) X -
          ((expect (step (square n) κ h) w)^[k] (single i)) Y| ≤
        (lead p (bond κ) (activity κ h) + err p (bond κ) (activity κ h))^k := by
  obtain ⟨w,lam,hw,hp,he,H⟩ := ising_operator n hn hr
  obtain ⟨W⟩ := comparable ∅ (W := step (square n) κ h) (fun _ _ => Real.exp_pos _)
  have h1 := kernel_one W hw
  exact ⟨w,lam,hw,hp,he,h1,spin_decay h1 hr H⟩

end Spin

#print axioms Spin.hit_osc
#print axioms Spin.variation
#print axioms Spin.rate_small
#print axioms Spin.expect_pack
#print axioms Spin.contract_step
#print axioms Spin.decay
#print axioms Spin.spin_decay
#print axioms Spin.ising_decay
