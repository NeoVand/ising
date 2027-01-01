import RenewDirectionFinite

/-! Strict increase of the physical inverse correlation length in
every nonzero lattice direction, including from a zero-field phase
where the undisturbed axial mass may vanish. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}
variable {V E : Type} [DecidableEq V]
variable {a d : ℝ} {x : Cubic}

theorem field_increment (hk : 0 < κ) (ha : 0 ≤ a) (hab : a ≤ b) (x : Cubic) :
    lengthRate hk ha x + ((taxicab x).toNat:ℝ) * 2 * log (cosh b / cosh a) ≤
      lengthRate hk (ha.trans hab) x := by
  by_cases hx : x = 0
  · simp [hx,taxicab,rate_zero]
  apply le_of_tendsto_of_tendsto ((inverse_length hk ha x).add_const _)
    (inverse_length hk (ha.trans hab) x)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hne : n • x ≠ 0 := by
    intro he
    apply hx
    ext i
    have h := congrFun he i
    simp only [Pi.smul_apply,nsmul_eq_mul,Pi.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  have hp : 0 < C a (cubicK κ) (n • x) 0 := (physicalCorrelation hk ha).pos _
  have hq : 0 < C b (cubicK κ) (n • x) 0 := (physicalCorrelation hk (ha.trans hab)).pos _
  have hu := bulk_field_decay hk.le ha hab hne
  rw [taxicab_scale] at hu
  have hl := log_le_log hq hu
  have he : log (cosh a/cosh b) = -log (cosh b/cosh a) := by
    rw [←log_inv,inv_div]
  have hm : 0 ≤ log (cosh b/cosh a) :=
    log_nonneg ((one_le_div (cosh_pos _)).mpr
      (cosh_le_cosh.mpr (by rw [abs_of_nonneg ha,abs_of_nonneg (ha.trans hab)]; exact hab)))
  rw [log_mul (by positivity) hp.ne',log_pow,log_pow,he] at hl
  push_cast at hl
  rw [le_div_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne']
  linarith only [hl,hm]

theorem field_strict (hk : 0 < κ) (ha : 0 ≤ a) (hab : a < b) (hx : x ≠ 0) :
    lengthRate hk ha x < lengthRate hk (ha.trans hab.le) x := by
  have ht : 0 < taxicab x := by
    by_contra! hc
    apply hx
    unfold taxicab at hc
    simp only [abs_eq_max_neg] at hc
    ext j
    fin_cases j <;> simp <;> omega
  have hp : 0 < (taxicab x).toNat := by omega
  have hm := log_pos ((one_lt_div (cosh_pos a)).mpr (cosh_lt_cosh.mpr
    (show |a| < |b| by rw [abs_of_nonneg ha,abs_of_nonneg (ha.trans hab.le)]; exact hab)))
  apply lt_of_lt_of_le _ (field_increment hk ha hab.le x)
  exact lt_add_of_pos_right _ (by positivity)

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.field_increment
#print axioms FieldParity.Local.Zero.field_strict
