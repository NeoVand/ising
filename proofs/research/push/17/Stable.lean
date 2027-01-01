import Directional

/-! Extend the directionwise limits to all real vectors by rounding. -/
open IsingWind IsingWind.Flat Spin Finset Real Filter
open scoped Topology
noncomputable section
namespace BulkBridge

abbrev Vec := Fin 3 → ℝ

def lift : Cubic →+ Vec where
  toFun x i := x i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

def down (x : Vec) : Cubic := fun i => ⌊x i⌋

def scale (x : Vec) (n : ℕ) := (n:ℝ) • x

variable {p u z : ℝ} (hr : Regime p u z)

def factor (p u z : ℝ) := -log (lead p u z/2)

include hr in
theorem factor_pos : 0 < factor p u z := by
  have hh := comparison hr e₁
  simp [length₁,len,atSite,e₁] at hh
  exact (log_pos (show (1:ℝ) < 2 by norm_num)).trans_le (hh.1.trans hh.2)

theorem length_bound (x : Cubic) {b : ℝ} (h : ∀ i, |(x i : ℝ)| ≤ b) :
    (length₁ x : ℝ) ≤ 3*b := by
  simp [length₁,len,atSite]
  linarith [h 0,h 1,h 2]

theorem triangular (x y : Vec) :
    (physical hr).ξ (down (x+y)) ≤ (physical hr).ξ (down x) + (physical hr).ξ (down y)
      + 6*factor p u z := by
  let v := down (x+y) - (down x + down y)
  have hv : (length₁ v : ℝ) ≤ 3*2 := by
    apply length_bound
    intro i
    simp only [v,down,Pi.sub_apply,Pi.add_apply,Int.cast_sub,Int.cast_add]
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (x i+y i), Int.lt_floor_add_one (x i+y i),
      Int.floor_le (x i),Int.lt_floor_add_one (x i),Int.floor_le (y i),Int.lt_floor_add_one (y i)]
  have hc : (physical hr).ξ v ≤ 6*factor p u z :=
    (comparison hr v).2.trans (mul_le_mul_of_nonneg_right (by linarith) (factor_pos hr).le)
  have ha := norm_add hr (down x + down y) v
  rw [show down x + down y + v = down (x+y) by unfold v; abel] at ha
  linarith [norm_add hr (down x) (down y)]

def approx (x : Vec) (n : ℕ) := (physical hr).ξ (down (scale x n)) + 6*factor p u z

theorem sub (x : Vec) : Subadditive (approx hr x) := by
  intro m n
  unfold approx
  rw [show scale x (m+n) = scale x m + scale x n by simp [scale,add_smul]]
  linarith [triangular hr (scale x m) (scale x n)]

def stable (x : Vec) := (sub hr x).lim

theorem stable_limit (x : Vec) :
    Tendsto (fun n : ℕ => (physical hr).ξ (down (scale x n)) / n)
      atTop (𝓝 (stable hr x)) := by
  have h : Tendsto (fun n : ℕ => approx hr x n / n) atTop (𝓝 (stable hr x)) := by
    apply (sub hr x).tendsto_lim
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact add_nonneg ((mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))).trans
      (comparison hr _).1) (mul_nonneg (by norm_num) (factor_pos hr).le)
  have hh := h.sub (tendsto_const_div_atTop_nhds_zero_nat (6*factor p u z))
  simpa only [approx,add_div,add_sub_cancel_right,sub_zero] using hh

theorem stable_lift (v : Cubic) : stable hr (lift v) = (physical hr).ξ v := by
  apply tendsto_nhds_unique (stable_limit hr (lift v))
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hd : down (scale (lift v) n) = n • v := by
    ext i
    simpa [down,scale,lift] using (Int.floor_intCast (R := ℝ) ((n:ℤ)*v i))
  rw [hd,norm_mul]
  field_simp

theorem stable_add (x y : Vec) :
    stable hr (x+y) ≤ stable hr x + stable hr y := by
  have hh := ((stable_limit hr x).add (stable_limit hr y)).add
    (tendsto_const_div_atTop_nhds_zero_nat (6*factor p u z))
  rw [add_zero] at hh
  apply le_of_tendsto_of_tendsto (stable_limit hr (x+y)) hh
  filter_upwards with n
  rw [← add_div,← add_div,show scale (x+y) n = scale x n + scale y n by simp [scale,smul_add]]
  exact div_le_div_of_nonneg_right (triangular hr _ _) (Nat.cast_nonneg _)

end BulkBridge

#print axioms BulkBridge.factor_pos
#print axioms BulkBridge.length_bound
#print axioms BulkBridge.triangular
#print axioms BulkBridge.sub
#print axioms BulkBridge.stable_limit
#print axioms BulkBridge.stable_lift
#print axioms BulkBridge.stable_add
