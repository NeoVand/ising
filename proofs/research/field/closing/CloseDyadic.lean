import FieldEstimator

/-! Transfer an explicit finite drop at one scale and its doublings to
the infinite-volume pressure. Keep the actual contraction ratio of the
first step for a sharper geometric bound. -/
noncomputable section
namespace FieldParity.Local.Zero
open Filter Topology Real

theorem first_ratio {c : ℝ} {m : ℕ} (hm : 0 < m)
    (hu : (m:ℝ)^2 * exp (1 - c*m) ≤ 1/8) : exp (-c * m) ≤ 1/8 := by
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  exact (exp_le_exp.mpr (show -c * m ≤ 1 - c*m by linarith)).trans
    ((le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ h)).trans hu)

theorem double_test {c : ℝ} {m : ℕ} (hm : 0 < m)
    (hu : (m:ℝ)^2 * exp (1 - c*m) ≤ 1/8) :
    ((2*m:ℕ):ℝ)^2 * exp (1 - c*(2*m:ℕ)) ≤ 1/8 := by
  have hs := first_ratio hm hu
  push_cast
  rw [show 1 - c*(2*(m:ℝ)) = 1-c*m + -c*m by ring,exp_add]
  calc
    _ = 4 * ((m:ℝ)^2 * exp (1-c*m)) * exp (-c*m) := by ring
    _ ≤ 4 * (1/8) * (1/8) := mul_le_mul
      (mul_le_mul_of_nonneg_left hu (by norm_num)) hs (exp_pos _).le (by norm_num)
    _ ≤ 1/8 := by norm_num

theorem pressure_ratio {κ h c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 0 < n)
    (hu : (n:ℝ)^2 * exp (1 - c*n) ≤ 1/8)
    (hd : ∀ m : ℕ, n ≤ m → (m:ℝ)^2 * exp (1 - c*m) ≤ 1/8 →
      0 ≤ FieldTower.base κ h m - FieldTower.base κ h (2*m) ∧
      FieldTower.base κ h m - FieldTower.base κ h (2*m) ≤ 3 * exp (1 - c*m) / m) :
    0 ≤ FieldTower.base κ h n - FieldTower.bulk κ h ∧
    (1 - exp (-c*n)/2) * (FieldTower.base κ h n - FieldTower.bulk κ h) ≤
      3 * exp (1 - c*n) / n := by
  let p := FieldTower.base κ h
  let cost := fun m : ℕ => 3 * exp (1 - c*m) / m
  let q := exp (-c*n)/2
  have hq : 0 ≤ 1-q := by unfold q; linarith [first_ratio hn hu]
  have step (m : ℕ) (hl : n ≤ m) : cost (2*m) ≤ q * cost m := by
    have he : exp (-c*m) ≤ exp (-c*n) :=
      exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hl) (by linarith))
    calc
      cost (2*m) = (exp (-c*m)/2) * cost m := by
        unfold cost
        push_cast
        rw [show 1 - c*(2*(m:ℝ)) = 1-c*m + -c*m by ring,exp_add]
        ring
      _ ≤ q * cost m := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right he (by norm_num)) (by unfold cost; positivity)
  let d := fun j : ℕ => n*2^j
  have he (j : ℕ) : d (j+1) = 2*d j := by unfold d; rw [pow_succ]; ring
  have H (j : ℕ) : (d j:ℝ)^2 * exp (1 - c*d j) ≤ 1/8 ∧
      0 ≤ p n - p (d j) ∧ (1-q) * (p n - p (d j)) + cost (d j) ≤ cost n := by
    induction j with
    | zero => simpa [d] using hu
    | succ j ih =>
      rw [he]
      have hl : n ≤ d j := Nat.le_mul_of_pos_right _ (by positivity)
      obtain ⟨hs,ha,hb⟩ := ih
      obtain ⟨ht,hc'⟩ := hd _ hl hs
      change 0 ≤ p (d j) - p (2*d j) at ht
      change p (d j) - p (2*d j) ≤ cost (d j) at hc'
      refine ⟨double_test (hn.trans_le hl) hs,by linarith,?_⟩
      linarith [mul_le_mul_of_nonneg_left hc' hq,step (d j) hl]
  have ht : Tendsto d atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
    exact fun _ => Nat.le_mul_of_pos_left _ hn
  have hp := ((FieldTower.converges κ h).comp ht).const_sub (p n)
  have hz : Tendsto cost atTop (𝓝 0) := by
    have hu' : Tendsto (fun m : ℕ => 3 * exp 1 / m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu'
    · intro m
      unfold cost
      positivity
    intro m
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (sub_le_self _ (by positivity))) (by norm_num)) (Nat.cast_nonneg _)
  refine ⟨ge_of_tendsto hp (Eventually.of_forall fun j => (H j).2.1),?_⟩
  have hlim := (hp.const_mul (1-q)).add (hz.comp ht)
  rw [add_zero] at hlim
  exact le_of_tendsto hlim (Eventually.of_forall fun j => (H j).2.2)

theorem pressure_bound {κ h c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 0 < n)
    (hu : (n:ℝ)^2 * exp (1 - c*n) ≤ 1/8)
    (hd : ∀ m : ℕ, n ≤ m → (m:ℝ)^2 * exp (1 - c*m) ≤ 1/8 →
      0 ≤ FieldTower.base κ h m - FieldTower.base κ h (2*m) ∧
      FieldTower.base κ h m - FieldTower.base κ h (2*m) ≤ 3 * exp (1 - c*m) / m) :
    0 ≤ FieldTower.base κ h n - FieldTower.bulk κ h ∧
    FieldTower.base κ h n - FieldTower.bulk κ h ≤ 6 * exp (1 - c*n) / n := by
  obtain ⟨ha,hb⟩ := pressure_ratio hc hn hu hd
  have hh : 1/2 ≤ 1 - exp (-c*n)/2 := by linarith [first_ratio hn hu]
  refine ⟨ha,?_⟩
  rw [show 6 * exp (1 - c*n) / n = 2 * (3 * exp (1 - c*n) / n) by ring]
  linarith [mul_le_mul_of_nonneg_right hh ha]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.double_test
#print axioms FieldParity.Local.Zero.pressure_ratio
#print axioms FieldParity.Local.Zero.pressure_bound
