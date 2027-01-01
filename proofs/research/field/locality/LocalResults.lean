import LocalLattice
import LocalHighTemp
import OpeningSusceptSource
import GlueBulkSwitchMoment
import LocalMoment
import LocalFromLaw

/-! Common entry point. The two physical theorems below use no renewal
law, no dispersion and no geometric regularity inputs. -/
noncomputable section
namespace FieldParity.Local
open IsingCover Finset Real Filter Topology IsingWind.Flat
open scoped Classical
variable {κ h d : ℝ} {x : Cubic}

theorem thermal_lower (hk : 0 < κ) (hd : 0 ≤ d) (hs : 5*tanh κ*exp d < 1) (x : Cubic) :
    ((taxicab x).toNat:ℝ) * d ≤ lengthRate hk (le_refl 0) x := by
  let D := ((taxicab x).toNat:ℝ)*d
  let L := 1 + 6 * Suscept.tail κ (exp d)
  have h0 : Tendsto (fun n : ℕ => log L / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => D - log L / (n:ℝ)) atTop (𝓝 D) := by
    simpa using h0.const_sub D
  apply le_of_tendsto_of_tendsto ht (inverse_length hk le_rfl x)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let v := n • x
  have hp : 0 < C 0 (cubicK κ) v 0 := (physicalCorrelation hk le_rfl).pos _
  have ha (A : Finset Cubic) : 0 ≤ bulk 0 (cubicK κ) A :=
    ge_of_tendsto (limit _ _ le_rfl (cubic_pos hk.le) A) (Eventually.of_forall
      fun _ => local_nonneg _ _ le_rfl (cubic_pos hk.le) _ _)
  have hb : C 0 (cubicK κ) v 0 ≤ two κ 0 v :=
    sub_le_self _ (mul_nonneg (ha _) (ha _))
  have hu := Suscept.limit_bound hk.le hd hs {v}
  rw [sum_singleton,Suscept.tilt] at hu
  have hv := log_le_log (mul_pos (exp_pos _) hp) ((mul_le_mul_of_nonneg_left hb
    (exp_pos _).le).trans hu)
  rw [log_mul (exp_pos _).ne' hp.ne',log_exp] at hv
  have he : (taxicab v:ℝ) = (n:ℝ)*(taxicab x).toNat := by
    have hn : 0 ≤ taxicab v := by unfold taxicab; positivity
    have hc : taxicab v = ((n*(taxicab x).toNat : ℕ):ℤ) :=
      (Int.toNat_of_nonneg hn).symm.trans (congrArg Nat.cast (taxicab_scale x n))
    exact_mod_cast hc
  rw [he] at hv
  have hr : (0:ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hr,sub_mul,div_mul_cancel₀ _ hr.ne']
  unfold D L
  unfold v at hv
  linarith

theorem hamiltonian_positive (hk : 0 < κ) (hh : 0 < h) (hx : x ≠ 0) :
    HasSum (fun z : Source x => z.val.weight κ h) (C h (cubicK κ) x 0) ∧
    (∑' z : Source x, cosh (2*h)^z.val.sites.card * z.val.weight κ h) ≤
      2 * two κ h x - C h (cubicK κ) x 0 ∧
    0 < lengthRate hk hh.le x ∧
    Tendsto (fun n : ℕ => -log (C h (cubicK κ) (n • x) 0) / n) atTop
      (𝓝 (lengthRate hk hh.le x)) ∧
    C h (cubicK κ) x 0 ≤ exp (-lengthRate hk hh.le x) :=
  ⟨bulk_components hk.le hh hx,(exponential_size hk.le hh hx).2,
    rate_strict hk hh.le hh hx,inverse_length hk hh.le x,upper_from_rate hk hh.le x⟩

theorem hamiltonian_zero (hk : 0 < κ) (hd : 0 ≤ d) (hs : 5*tanh κ*exp d < 1) (hx : x ≠ 0) :
    HasSum (fun z : Source x => z.val.weight κ 0) (C 0 (cubicK κ) x 0) ∧
    HasSum (fun z : Source x => (z.val.sites.card:ℝ) * z.val.weight κ 0)
      (∑' y, contact κ 0 x y) ∧
    ((taxicab x).toNat:ℝ) * d ≤ lengthRate hk (le_refl 0) x ∧
    ∀ r : ℕ, C 0 (cubicK κ) x 0 - partialMass κ 0 x r ≤
      (6 * (tanh κ / (1 - 5*tanh κ*exp d))) * exp (-d*r) := by
  have hu : 5*tanh κ < 1 := lt_of_le_of_lt (le_mul_of_one_le_right
    (mul_nonneg (by norm_num) (Suscept.tanh_nn hk.le)) (one_le_exp_iff.mpr hd)) hs
  exact ⟨zero_components hk.le hu hx,bulk_first_moment hk.le hx (susceptibility_bound hk.le hu).1,
    thermal_lower hk hd hs x,fun r => (zero_field_remainder hk.le hd hs hx r).2⟩

end FieldParity.Local
#print axioms FieldParity.Local.thermal_lower
#print axioms FieldParity.Local.hamiltonian_positive
#print axioms FieldParity.Local.hamiltonian_zero
