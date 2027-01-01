import ColorGauge
noncomputable section
open IsingCover IsingCover.Graph FieldParity Real Finset
open scoped Classical
namespace FieldColor
variable {V E : Type*} (G : Graph V E) (a : Config V E)
variable [Fintype V] [Fintype E] [DecidableEq V]

theorem suppress {f : Mask E} {n : ℕ} {h : ℝ} (hf : Local G f n)
    (hn : 0 < n) (hh : 0 < h) (ha : FieldParity.Empty G a) :
    (1-penalty h n)^(Fintype.card V/n) * colors G a (untwisted E) (q h) ≤
    colors G a f (q h) := by
  let F := fun r : {r // Roots G a r} => (cluster G a r.val).card
  let b := 1-penalty h n
  let s := univ.filter (fun r => n ≤ F r)
  have hs : s.card ≤ Fintype.card V/n := (Nat.le_div_iff_mul_le hn).mpr (count G a n)
  have hb : 0 < b := sub_pos.mpr (penalty_bounds hh hn).2
  have hb' : b ≤ 1 := sub_le_self _ (penalty_bounds hh hn).1.le
  have hq := (q_bounds h).1
  rw [product_formula,product_formula]
  simp only [base_flux,one_mul]
  have hp : b^(Fintype.card V/n) ≤ ∏ r, (if n ≤ F r then b else 1) := by
    rw [← prod_filter,prod_const]
    exact pow_le_pow_of_le_one hb.le hb' hs
  apply le_trans (mul_le_mul_of_nonneg_right hp (prod_nonneg fun _ _ => by positivity))
  rw [← prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro i _
    split <;> positivity
  intro i _
  change (if n ≤ F i then b else 1)*(1+q h ^ (F i)) ≤
    1+flux G a f (mark G a i.val)*q h^(F i)
  split_ifs with hm
  · apply (color_cost h hm).trans
    have hu := mul_le_mul_of_nonneg_right (lower_sign G a f (mark G a i.val))
      (pow_nonneg hq.le (F i))
    linarith
  · rw [neutral G a hf ha i (lt_of_not_ge hm)]
    simp

variable [DecidableEq E]
theorem lower_cover {f : Mask E} {n : ℕ} {h : ℝ} (hf : Local G f n)
    (hn : 0 < n) (hh : 0 < h) (he : ∀ v, G.h v = h) (hk : ∀ e, 0 ≤ G.K e) :
    (1-penalty h n)^(Fintype.card V/n) * G.Z^2 ≤ G.coverZ f := by
  rw [← G.coverZ_base,color_sum G _ he,color_sum G _ he,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs with ha
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (suppress G i hf hn hh ha)
      (mul_nonneg (fixed_nonneg G i hk (fun v => (he v).symm ▸ hh.le)) (Nat.cast_nonneg _))
  · simp

theorem log_bounds {f : Mask E} {n : ℕ} {h : ℝ} (hf : Local G f n)
    (hn : 0 < n) (hh : 0 < h) (he : ∀ v, G.h v = h) (hk : ∀ e, 0 ≤ G.K e) :
    0 ≤ 2 * log G.Z - log (G.coverZ f) ∧
    2 * log G.Z - log (G.coverZ f) ≤
      (Fintype.card V/n : ℕ) * -log (1-penalty h n) := by
  have hz := G.Z_pos
  have ha := sub_pos.mpr (penalty_bounds hh hn).2
  have hc := log_le_log (G.coverZ_pos f) (G.cover_le_square hk f)
  have hl := log_le_log (by positivity) (lower_cover G hf hn hh he hk)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at hl
  rw [log_pow] at hc
  norm_num at hc hl
  constructor <;> linarith
end FieldColor
#print axioms FieldColor.suppress
#print axioms FieldColor.lower_cover
#print axioms FieldColor.log_bounds
