import ShiftCoefficient

/-! A local real estimate at z=0 excludes the low powers exactly. No
positivity of the coefficients and no bound on the local constant needed. -/
noncomputable section
open Filter Topology Real Finset
namespace ColorTail
variable {a : ℕ → ℝ} {z C : ℝ} {n : ℕ}

theorem majorant (ha : ∀ j, |a j| ≤ 2) (hz : 0 < z) (i : ℕ) :
    ‖a i * z^i‖ ≤ 2 * z^i := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos hz _)]
  exact mul_le_mul_of_nonneg_right (ha i) (pow_pos hz _).le

theorem summable (ha : ∀ j, |a j| ≤ 2) (hz : 0 < z) (hz' : z < 1) :
    Summable (fun j => a j * z^j) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one hz.le hz').mul_left 2) (majorant ha hz)

theorem geometric (ha : ∀ j, |a j| ≤ 2) (hz : 0 < z) (hz' : z < 1) :
    |∑' j, a j * z^j| ≤ 2/(1-z) := by
  have h := (summable ha hz hz').norm
  rw [← Real.norm_eq_abs]
  apply le_trans (norm_tsum_le_tsum_norm h)
  have k := h.tsum_le_tsum (majorant ha hz)
    ((summable_geometric_of_lt_one hz.le hz').mul_left 2)
  simpa only [tsum_mul_left,tsum_geometric_of_lt_one hz.le hz',div_eq_mul_inv] using k

theorem split (ha : ∀ j, |a j| ≤ 2) (hz : 0 < z) (hz' : z < 1) :
    ∑' j, a j * z^j = a 0 + (∑' j, a (j+1) * z^j)*z := by
  rw [(summable ha hz hz').tsum_eq_zero_add,pow_zero,mul_one,← tsum_mul_right]
  simp_rw [pow_succ,mul_assoc]

theorem leading (ha : ∀ j, |a j| ≤ 2)
    (h : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), |∑' j, a j * x^j| ≤ C * x^(n+1)) :
    a 0 = 0 := by
  have ht : Tendsto (fun x : ℝ => (|C|+4)*x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hi : Tendsto (fun x : ℝ => x) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hi.const_mul (|C|+4)
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto ht
  filter_upwards [h, Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with x hx hx'
  have hp := hx'.1
  have hu : x < 1 := by linarith [hx'.2]
  have hd : |∑' j, a (j+1)*x^j| ≤ 4 := by
    apply (geometric (a := fun j => a (j+1)) (fun j => ha _) hp hu).trans
    exact (div_le_iff₀ (by linarith : 0 < 1-x)).mpr (by linarith [hx'.2])
  rw [split ha hp hu] at hx
  have he := hx.trans (mul_le_mul (le_abs_self C)
    (pow_le_of_le_one hp.le hu.le n.succ_ne_zero) (by positivity) (abs_nonneg _))
  have hf := abs_sub_abs_le_abs_sub (a 0) (a 0 + (∑' j, a (j+1)*x^j)*x)
  rw [sub_add_cancel_left,abs_neg,abs_mul,abs_of_pos hp] at hf
  linarith only [hf,he,mul_le_mul_of_nonneg_right hd hp.le]

theorem vanish (ha : ∀ j, |a j| ≤ 2)
    (h : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), |∑' j, a j * x^j| ≤ C * x^n) :
    ∀ i < n, a i = 0 := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have h₀ := leading ha h
    have h₁ : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), |∑' j, a (j+1) * x^j| ≤ C * x^n := by
      filter_upwards [h,Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with x hx hx'
      rw [split ha hx'.1 hx'.2,h₀,zero_add,abs_mul,abs_of_pos hx'.1,pow_succ,← mul_assoc] at hx
      exact le_of_mul_le_mul_right hx hx'.1
    rintro (_ | i) hi
    · exact h₀
    · exact ih (a := fun j => a (j+1)) (fun j => ha _) h₁ i (by omega)

theorem bound (ha : ∀ j, |a j| ≤ 2)
    (h : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), |∑' j, a j * x^j| ≤ C * x^n)
    (hz : 0 < z) (hz' : z < 1) : |∑' j, a j * z^j| ≤ 2*z^n/(1-z) := by
  have hh : ∑ j ∈ range n, a j * z^j = 0 :=
    sum_eq_zero fun j hj => by rw [vanish ha h j (mem_range.mp hj),zero_mul]
  rw [← (summable ha hz hz').sum_add_tsum_nat_add n,hh,zero_add]
  simp_rw [pow_add,← mul_assoc,tsum_mul_right]
  rw [abs_mul,abs_of_pos (pow_pos hz _)]
  apply (mul_le_mul_of_nonneg_right
    (geometric (a := fun i => a (i+n)) (fun i => ha _) hz hz') (pow_pos hz n).le).trans
  exact le_of_eq (by ring)

end ColorTail
#print axioms ColorTail.majorant
#print axioms ColorTail.summable
#print axioms ColorTail.geometric
#print axioms ColorTail.split
#print axioms ColorTail.leading
#print axioms ColorTail.vanish
#print axioms ColorTail.bound

