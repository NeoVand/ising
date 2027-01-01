import Stable

open IsingWind IsingWind.Flat Spin Finset Real Filter
open scoped Topology
noncomputable section
namespace BulkBridge

variable {p u z : ℝ} (hr : Regime p u z)



theorem radius (x y : Cubic) {r : ℝ}
    (h : ∀ i, |(x i:ℝ)-(y i:ℝ)| ≤ r) :
    |(physical hr).ξ x - (physical hr).ξ y| ≤ 3*r*factor p u z := by
  have hv := length_bound (x-y) (b:=r) (by simpa using h)
  have ht := (comparison hr (x-y)).2.trans
    (mul_le_mul_of_nonneg_right hv (factor_pos hr).le)
  have h₁ := norm_add hr (x-y) y
  have h₂ := norm_add hr (y-x) x
  rw [sub_add_cancel] at h₁ h₂
  rw [← neg_sub x y,norm_neg] at h₂
  unfold factor
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem stable_nonneg (x : Vec) : 0 ≤ stable hr x := by
  apply ge_of_tendsto (stable_limit hr x)
  filter_upwards with n
  exact div_nonneg ((mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))).trans
    (comparison hr _).1) (Nat.cast_nonneg _)

theorem stable_zero : stable hr 0 = 0 := by
  have hh := comparison hr 0
  simp [length₁,len] at hh
  simpa using (stable_lift hr 0).trans (le_antisymm hh.2 hh.1)

theorem stable_eq_zero (x : Vec) : stable hr x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_,fun e => e.symm ▸ stable_zero hr⟩
  ext i
  have ht := (stable_limit hr x).add (tendsto_const_div_atTop_nhds_zero_nat (log 2))
  rw [h,zero_add] at ht
  have he : |x i| * log 2 ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    let v := down (scale x n)
    have hi : |(v i:ℝ)| ≤ (length₁ v:ℝ) := by
      fin_cases i <;> simp [length₁,len,atSite] <;> linarith [abs_nonneg (v 0:ℝ),
        abs_nonneg (v 1:ℝ),abs_nonneg (v 2:ℝ)]
    have hd : |(n:ℝ)*x i| ≤ (length₁ v:ℝ)+1 := by
      have hv : v i = ⌊(n:ℝ)*x i⌋ := rfl
      rw [abs_le] at hi ⊢
      rw [hv] at hi
      constructor <;> linarith [Int.floor_le ((n:ℝ)*x i),Int.lt_floor_add_one ((n:ℝ)*x i)]
    rw [abs_mul, Nat.abs_cast] at hd
    rw [← add_div,le_div_iff₀ (by positivity : (0:ℝ) < n)]
    have hb := mul_le_mul_of_nonneg_right hd (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    change _ ≤ (physical hr).ξ v + _
    linarith [(comparison hr v).1]
  exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_left he
    (log_pos (by norm_num : (1:ℝ) < 2))) (abs_nonneg _))

theorem stable_neg (x : Vec) : stable hr (-x) = stable hr x := by
  have ht := (stable_limit hr (-x)).sub (stable_limit hr x)
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique ht
  have h0 := tendsto_const_div_atTop_nhds_zero_nat (3*2*factor p u z)
  apply squeeze_zero_norm' _ h0
  filter_upwards with n
  rw [← sub_div,Real.norm_eq_abs,abs_div,Nat.abs_cast,← norm_neg hr (down (scale x n))]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply radius
  intro i
  simp only [down,scale,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,mul_neg,Int.cast_neg]
  rw [abs_le]
  constructor <;> linarith [Int.floor_le ((n:ℝ)*x i),Int.lt_floor_add_one ((n:ℝ)*x i),
    Int.floor_le (-((n:ℝ)*x i)),Int.lt_floor_add_one (-((n:ℝ)*x i))]

theorem stable_positive_scale (x : Vec) {a : ℝ} (ha : 0 < a) :
    stable hr (a • x) = a * stable hr x := by
  let m := fun n : ℕ => ⌊a * n⌋₊
  have hm : Tendsto m atTop atTop := tendsto_nat_floor_mul_atTop a ha
  have ht : Tendsto (fun n : ℕ => (physical hr).ξ (down (scale x (m n))) / n)
      atTop (𝓝 (a * stable hr x)) := by
    apply (((tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop).mul
      ((stable_limit hr x).comp hm)).congr'
    filter_upwards [hm.eventually (eventually_gt_atTop (0:ℕ))] with n hn
    change (m n:ℝ) / n * (_ / (m n:ℝ)) = _
    change 0 < m n at hn
    field_simp
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique ((stable_limit hr (a • x)).sub ht)
  apply squeeze_zero_norm' _ (tendsto_const_div_atTop_nhds_zero_nat (3*(‖x‖+2)*factor p u z))
  filter_upwards with n
  rw [← sub_div,Real.norm_eq_abs,abs_div,Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply radius
  intro i
  have he : |(n:ℝ)*(a*x i) - m n*x i| ≤ ‖x‖ := by
    rw [show (n:ℝ)*(a*x i) - m n*x i = (a*n-(m n:ℝ))*x i by ring,abs_mul]
    have hm₁ : (m n:ℝ) ≤ a*n := Nat.floor_le (by positivity)
    have hm₂ : a*n < (m n:ℝ) + 1 := Nat.lt_floor_add_one _
    rw [abs_of_nonneg (sub_nonneg.mpr hm₁)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (norm_le_pi_norm x i)
  simp only [down,scale,Pi.smul_apply,smul_eq_mul]
  rw [abs_le] at he ⊢
  constructor <;> linarith [Int.floor_le ((n:ℝ)*(a*x i)), Int.lt_floor_add_one ((n:ℝ)*(a*x i)),
    Int.floor_le ((m n:ℝ)*x i),Int.lt_floor_add_one ((m n:ℝ)*x i)]

theorem stable_scale (a : ℝ) (x : Vec) : stable hr (a • x) = ‖a‖ * stable hr x := by
  rw [Real.norm_eq_abs]
  rcases lt_trichotomy a 0 with hn|rfl|hp
  · have h := stable_positive_scale hr x (neg_pos.mpr hn)
    rwa [neg_smul,stable_neg,← abs_of_neg hn] at h
  · simp [stable_zero hr]
  rw [abs_of_pos hp, stable_positive_scale hr x hp]

end BulkBridge

#print axioms BulkBridge.radius
#print axioms BulkBridge.stable_nonneg
#print axioms BulkBridge.stable_zero
#print axioms BulkBridge.stable_eq_zero
#print axioms BulkBridge.stable_neg
#print axioms BulkBridge.stable_positive_scale
#print axioms BulkBridge.stable_scale
