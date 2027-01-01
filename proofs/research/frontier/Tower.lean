import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases

/-! The three signature drops in a double-period tower and their bulk
limit. Rates are in lattice units, not per site. No interchange of a
large-size limit and an infinite sum is assumed. -/
open Real Filter Topology Finset
noncomputable section
namespace IsingTower
def scale (d : ℝ) (n : ℕ) := exp (-d * n)
def Rate (x : ℕ → ℝ) (d : ℝ) : Prop :=
  (∀ a < d, ∀ᶠ n in atTop, x n ≤ scale a n) ∧
  (∀ b > d, ∀ᶠ n in atTop, scale b n ≤ x n)

lemma scale_pos (d : ℝ) (n : ℕ) : 0 < scale d n := exp_pos _
lemma scale_anti {a b : ℝ} (hab : a ≤ b) (n : ℕ) : scale b n ≤ scale a n :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) (by positivity))

lemma vanishes {d : ℝ} (hd : 0 < d) : Tendsto (scale d) atTop (𝓝 0) := by
  have hh : exp (-d) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hd)
  apply (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le hh).congr'
  filter_upwards with n
  unfold scale
  rw [mul_comm (-d), Real.exp_nat_mul]

lemma absorb {a b C : ℝ} (hab : a < b) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^k * scale b n ≤ scale a n := by
  have hh : exp (-(b-a)) < 1 := exp_lt_one_iff.mpr (by linarith)
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one k (exp_pos _).le hh).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  change C * ((n:ℝ)^k * (exp (-(b-a)))^n) < 1 at hn
  rw [← Real.exp_nat_mul] at hn
  have he := mul_le_mul_of_nonneg_right hn.le (scale_pos a n).le
  unfold scale at *
  rw [mul_assoc C, mul_assoc, ← Real.exp_add, one_mul] at he
  convert he using 1 ; ring_nf

lemma Rate.limit {x : ℕ → ℝ} {d : ℝ} (h : Rate x d) :
    Tendsto (fun n => -log (x n) / (n:ℝ)) atTop (𝓝 d) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨c, hac, hcd⟩ := exists_between ha
    filter_upwards [h.1 c hcd, h.2 (d+1) (by linarith), eventually_gt_atTop 0] with n hu hl hn
    have hx := (scale_pos _ _).trans_le hl
    have ht := Real.log_le_log hx hu
    unfold scale at ht
    rw [Real.log_exp] at ht
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [lt_div_iff₀ hn']
    nlinarith
  · intro b hb
    obtain ⟨c, hdc, hcb⟩ := exists_between hb
    filter_upwards [h.2 c hdc, eventually_gt_atTop 0] with n hl hn
    have ht := Real.log_le_log (scale_pos _ _) hl
    unfold scale at ht
    rw [Real.log_exp] at ht
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [div_lt_iff₀ hn']
    nlinarith


lemma dyadic {p : ℕ → ℝ} {P : ℝ} (hl : Tendsto p atTop (𝓝 P))
    (hd : ∀ᶠ n in atTop, p n ≤ p (2*n)) :
    ∀ᶠ n in atTop, p n ≤ P := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hd
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hpos
  have ht : Tendsto (fun k : ℕ => 2^k*n) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
    exact fun k => Nat.le_mul_of_pos_right _ hpos
  refine le_of_tendsto_of_tendsto tendsto_const_nhds (hl.comp ht) (Eventually.of_forall ?_)
  intro k
  change p n ≤ p (2^k*n)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact ih.trans (hN _ (hn.trans (Nat.le_mul_of_pos_left _ (by positivity))))

theorem telescope {p : ℕ → ℝ} {P d : ℝ} (hl : Tendsto p atTop (𝓝 P))
    (hd : 0 < d) (h : Rate (fun n => p n - p (2*n)) d) :
    Rate (fun n => p n - P) d := by
  constructor
  · intro a ha
    obtain ⟨c,hc,hcd⟩ := exists_between (max_lt ha hd)
    have hc0 : 0 < c := (le_max_right _ _).trans_lt hc
    have hac : a < c := (le_max_left _ _).trans_lt hc
    have hl' : Tendsto (fun n => p n - 2*scale c n) atTop (𝓝 P) := by
      simpa using hl.sub ((vanishes hc0).const_mul 2)
    have hm : ∀ᶠ n in atTop, p n - 2*scale c n ≤ p (2*n) - 2*scale c (2*n) := by
      filter_upwards [h.1 c hcd, (vanishes hc0).eventually
        (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n h1 h2
      have he : scale c (2*n) = scale c n * scale c n := by
        unfold scale
        rw [← exp_add, Nat.cast_mul, Nat.cast_ofNat]
        congr 1
        ring
      rw [he]
      nlinarith [scale_pos c n]
    filter_upwards [dyadic hl' hm, absorb (C := 2) hac 0] with n hu he
    simp only [pow_zero, mul_one] at he
    linarith
  · intro b hb
    have hm : ∀ᶠ n in atTop, -p n ≤ -p (2*n) := by
      filter_upwards [h.2 b hb] with n hn
      linarith [scale_pos b n]
    have h2 : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by decide : 0 < 2)) tendsto_id
    filter_upwards [h.2 b hb, h2.eventually (dyadic hl.neg hm)] with n he hp
    change -p (2*n) ≤ -P at hp
    linarith


def loss (q : ℝ) := -log (1-q)
lemma loss_bounds {q : ℝ} (h : 0 ≤ q) (hu : q ≤ 1/2) :
    q ≤ loss q ∧ loss q ≤ 2*q := by
  have hp : 0 < 1-q := by linarith
  have hl := log_le_sub_one_of_pos hp
  have hr := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hr
  unfold loss
  refine ⟨by linarith, hr.trans ?_⟩
  rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hp]
  nlinarith

lemma Rate.cover {x : ℕ → ℝ} {d B : ℝ} (h : Rate x d) (hd : 0 < d) (hB : 0 < B) :
    Rate (fun n : ℕ => loss (x n)/(B*n^3)) d := by
  have hsmall : ∀ᶠ n : ℕ in atTop, 0 ≤ x n ∧ x n ≤ 1/2 := by
    filter_upwards [h.2 (d+1) (by linarith), h.1 (d/2) (by linarith),
      (vanishes (half_pos hd)).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))]
      with n h1 h2 h3
    exact ⟨(scale_pos _ _).le.trans h1, h2.trans h3.le⟩
  constructor
  · intro a ha
    obtain ⟨c,hac,hcd⟩ := exists_between ha
    filter_upwards [hsmall, h.1 c hcd, absorb (C := 2/B) hac 0,
      eventually_ge_atTop (1:ℕ)] with n hs he h2 hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hn'' : 0 < (n:ℝ) := by linarith
    simp only [pow_zero, mul_one] at h2
    have hpow : 1 ≤ (n:ℝ)^3 := one_le_pow₀ hn'
    apply le_trans _ h2
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ 2*scale c n := (loss_bounds hs.1 hs.2).2.trans (by linarith)
      _ ≤ 2*scale c n * (n:ℝ)^3 := le_mul_of_one_le_right
        (mul_nonneg (by norm_num) (scale_pos _ _).le) hpow
      _ = _ := by field_simp
  · intro b hb
    obtain ⟨c,hdc,hcb⟩ := exists_between hb
    filter_upwards [hsmall, h.2 c hdc, absorb (C := B) hcb 3,
      eventually_gt_atTop (0:ℕ)] with n hs he ha hn
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact ha.trans (he.trans (loss_bounds hs.1 hs.2).1)


lemma Rate.add {x y : ℕ → ℝ} {d e : ℝ}
    (h : Rate x d) (k : Rate y e) :
    Rate (fun n => x n + y n) (min d e) := by
  constructor
  · intro a ha
    obtain ⟨c,hac,hc⟩ := exists_between ha
    filter_upwards [h.1 c (hc.trans_le (min_le_left _ _)), k.1 c (hc.trans_le (min_le_right _ _)),
      absorb (C := 2) hac 0] with n h₁ h₂ h₃
    simp only [pow_zero, mul_one] at h₃
    linarith
  · intro b hb
    rcases lt_or_ge d e with hd|hd
    · rw [min_eq_left hd.le] at hb
      filter_upwards [h.2 b hb, k.2 (e+1) (by linarith)] with n hx hy
      linarith [scale_pos (e+1) n]
    · rw [min_eq_right hd] at hb
      filter_upwards [k.2 b hb, h.2 (d+1) (by linarith)] with n hy hx
      linarith [scale_pos (d+1) n]

/-- Three exact logarithmic drops at volumes b n³, 2b n³ and 4b n³.
The remaining probabilistic input is the rate of each signature event. -/
theorem tower {p x y z : ℕ → ℝ} {P a b c V : ℝ}
    (hp : Tendsto p atTop (𝓝 P)) (hV : 0 < V)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : Rate x a) (hy : Rate y b) (hz : Rate z c)
    (heq : ∀ᶠ n in atTop, p n - p (2*n) =
      loss (x n)/(2*V*n^3) + loss (y n)/(4*V*n^3) + loss (z n)/(8*V*n^3)) :
    Tendsto (fun n : ℕ => -log (p n-P)/n) atTop (𝓝 (min (min a b) c)) := by
  apply Rate.limit
  refine telescope hp (lt_min (lt_min ha hb) hc) ?_
  have h := ((hx.cover ha (by positivity : 0 < 2*V)).add
    (hy.cover hb (by positivity : 0 < 4*V))).add (hz.cover hc (by positivity : 0 < 8*V))
  constructor
  · intro d hd
    filter_upwards [h.1 d hd, heq] with n hl he
    rw [he]
    exact hl
  · intro d hd
    filter_upwards [h.2 d hd, heq] with n hl he
    rw [he]
    exact hl

end IsingTower
#print axioms IsingTower.absorb
#print axioms IsingTower.Rate.limit
#print axioms IsingTower.dyadic
#print axioms IsingTower.telescope
#print axioms IsingTower.loss_bounds
#print axioms IsingTower.Rate.cover
#print axioms IsingTower.Rate.add
#print axioms IsingTower.tower

