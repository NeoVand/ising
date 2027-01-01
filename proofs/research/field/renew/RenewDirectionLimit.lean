import RenewDirectionTorus
import CloseContinuityZero

/-! Transfer the finite-system change of field to the infinite
system. At the lower endpoint we need no continuity of magnetization,
susceptibility, or correlation length. Continuity of pressure suffices. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}
variable {V E : Type} [DecidableEq V]
variable {a d : ℝ} {x : Cubic}
open FieldGlue.Box FieldTower
open scoped Fin.CommRing
variable {n R : ℕ}

theorem homogeneous_mono (hk : 0 ≤ κ) (ha : 0 ≤ a) (hab : a ≤ b) :
    FieldTower.bulk κ a ≤ FieldTower.bulk κ b := by
  apply le_of_tendsto_of_tendsto (converges κ a) (converges κ b)
  filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
  have : NeZero n := ⟨by omega⟩
  rw [cube_log hn,cube_log hn]
  exact div_le_div_of_nonneg_right
    (log_le_log (Graph.Z_pos _) (partition_rises hk ha hab 0)) (by positivity)

theorem pressure_cov_of_limit (hk : 0 < κ) (ha : 0 ≤ a) (hab : a ≤ b) (hx : x ≠ 0)
    (hlim : ∀ h : ℝ, 0 < h → Tendsto (periodC κ h x) atTop (𝓝 (C h (cubicK κ) x 0))) :
    C b (cubicK κ) x 0 ≤ exp (((taxicab x).toNat+1:ℝ) *
      (FieldTower.bulk κ a - FieldTower.bulk κ b))^2 * C a (cubicK κ) x 0 := by
  rcases hab.eq_or_lt with he|he
  · subst b
    simp
  let D : ℝ := (taxicab x).toNat+1
  have ht : Tendsto (FieldTower.bulk κ) (𝓝[>] a) (𝓝 (FieldTower.bulk κ a)) :=
    (bulk_field_continuous κ).continuousAt.continuousWithinAt
  apply ge_of_tendsto ((((ht.sub_const (FieldTower.bulk κ b)).const_mul D).rexp.pow
    2).mul_const (C a (cubicK κ) x 0))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds he)]
    with c h₁ h₂
  have hc : a < c := h₁
  have hb : c < b := h₂
  have hm : C c (cubicK κ) x 0 ≤ C a (cubicK κ) x 0 := by
    apply (bulk_field_decay hk.le ha hc.le hx).trans
    apply mul_le_of_le_one_left (show 0 ≤ C a (cubicK κ) x 0 from ((physicalCorrelation hk ha).pos _).le)
    have hq : cosh a / cosh c ≤ 1 :=
      (div_le_one (cosh_pos _)).mpr
        (cosh_le_cosh.mpr (by rw [abs_of_nonneg ha,abs_of_nonneg (ha.trans hc.le)]; exact hc.le))
    rw [←pow_mul]
    exact pow_le_one₀ (div_nonneg (cosh_pos _).le (cosh_pos _).le) hq
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  have hs := (((converges κ c).sub (converges κ b)).const_mul D).rexp
  apply le_of_tendsto_of_tendsto (hlim b (ha.trans_lt he))
    ((hs.pow 2).mul (hlim c (ha.trans_lt hc)))
  filter_upwards [eventually_ge_atTop (3:ℕ),eventually_gt_atTop
    (2*(taxicab x).toNat)] with n hn hr
  exact periodic_field_decay hk.le (ha.trans hc.le) hb.le hx hn hr

theorem pressure_increment_of_limit (hk : 0 < κ) (ha : 0 ≤ a) (hab : a ≤ b) (x : Cubic)
    (hlim : ∀ h : ℝ, 0 < h → ∀ z : Cubic,
      Tendsto (periodC κ h z) atTop (𝓝 (C h (cubicK κ) z 0))) :
    lengthRate hk ha x + ((taxicab x).toNat:ℝ) * 2 *
      (FieldTower.bulk κ b - FieldTower.bulk κ a) ≤ lengthRate hk (ha.trans hab) x := by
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
  have hu := pressure_cov_of_limit hk ha hab hne (fun h hh => hlim h hh _)
  rw [taxicab_scale] at hu
  have hl := log_le_log hq hu
  rw [log_mul (by positivity) hp.ne',log_pow,log_exp] at hl
  push_cast at hl
  rw [le_div_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne']
  linarith only [hl,homogeneous_mono hk.le ha hab]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.homogeneous_mono
#print axioms FieldParity.Local.Zero.pressure_cov_of_limit
#print axioms FieldParity.Local.Zero.pressure_increment_of_limit
