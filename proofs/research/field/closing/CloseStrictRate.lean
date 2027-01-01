import CloseStrict

/-! An explicit lower bound on the Hamiltonian direction rate throughout
the finite-susceptibility region, including an arbitrary non-axial ray. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ : ℝ} {r : ℕ} {x : Cubic}

theorem radius_pos (hx : x ≠ 0) : 0 < radius x := by
  by_contra! h
  apply hx
  have hm := mem_Icc.mp ((cube_mem 0 x).mpr (by simpa using h))
  ext j
  have ha : -((0:ℕ):ℤ) ≤ x j := hm.1 j
  have hb : x j ≤ ((0:ℕ):ℤ) := hm.2 j
  simp only [Pi.zero_apply]
  omega

theorem dilate_radius (k : ℕ) (x : Cubic) : radius (k • x) = (k:ℤ) * radius x := by
  simp only [radius,Pi.smul_apply,nsmul_eq_mul,abs_mul,Int.abs_natCast,
    mul_max_of_nonneg _ _ (Int.natCast_nonneg k)]

theorem dilate_outside (hx : x ≠ 0) {n : ℕ} (hn : 0 < n) (r : ℕ) :
    n • ((r+1) • x) ∉ cube ((n * (radius x).toNat - 1)*(r+1)) := by
  have hr := radius_pos hx
  have hp : 0 < n * (radius x).toNat := Nat.mul_pos hn (by omega)
  rw [cube_mem,not_le,dilate_radius,dilate_radius]
  calc
    _ < (↑((n * (radius x).toNat)*(r+1)) : ℤ) := by
      exact Int.ofNat_lt.mpr (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.succ_pos _))
    _ = _ := by
      rw [Nat.cast_mul,Nat.cast_mul,Int.toNat_of_nonneg hr.le]
      ring

theorem test_lower (hk : 0 < κ) (hf : passes κ r) (x : Cubic) :
    (radius x : ℝ) / (r+1:ℝ) ≤ lengthRate hk (le_refl 0) x := by
  by_cases hx : x = 0
  · simp [hx,radius,rate_zero]
  have hp := radius_pos hx
  rw [div_le_iff₀ (by positivity),mul_comm,←Nat.cast_succ,←rate_scale]
  let D := (radius x:ℝ)
  let L := 1 + log (budget (r+1))
  have h0 : Tendsto (fun n : ℕ => L / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => D - L / (n:ℝ)) atTop (𝓝 D) := by
    simpa using h0.const_sub D
  apply le_of_tendsto_of_tendsto ht (inverse_length hk le_rfl ((r+1) • x))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let v := n • ((r+1) • x)
  have hc : 0 < C 0 (cubicK κ) v 0 := (physicalCorrelation hk le_rfl).pos _
  have ha (A : Finset Cubic) : 0 ≤ bulk 0 (cubicK κ) A :=
    ge_of_tendsto (limit _ _ le_rfl (cubic_pos hk.le) A) (Eventually.of_forall
      fun _ => local_nonneg _ _ le_rfl (cubic_pos hk.le) _ _)
  have hb : C 0 (cubicK κ) v 0 ≤ two κ 0 v :=
    sub_le_self _ (mul_nonneg (ha _) (ha _))
  have hu := outside_two hk.le hf (dilate_outside hx hn r)
  have hv := log_le_log hc (hb.trans hu)
  have hq : budget (r+1) ≠ 0 := left_ne_zero_of_mul (hc.trans_le (hb.trans hu)).ne'
  have hd : 1 ≤ n * (radius x).toNat := Nat.mul_pos hn (by omega)
  have he : ((radius x).toNat:ℝ) = (radius x:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hp.le
  rw [log_mul hq (exp_pos _).ne', log_exp, Nat.cast_sub hd,Nat.cast_one,Nat.cast_mul,he] at hv
  have hr : (0:ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hr,sub_mul,div_mul_cancel₀ _ hr.ne']
  unfold D L
  unfold v at hv
  linarith

theorem test_strict (hk : 0 < κ) (hf : passes κ r) (hx : x ≠ 0) :
    0 < lengthRate hk (le_refl 0) x :=
  lt_of_lt_of_le (div_pos (by exact_mod_cast radius_pos hx) (by positivity)) (test_lower hk hf x)

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.test_lower
#print axioms FieldParity.Local.Zero.test_strict
