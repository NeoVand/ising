import ColorTrace
noncomputable section
open IsingCover IsingCover.Periodic IsingWind IsingWind.Flat TilePressure
open Real Finset Filter Topology
open scoped Classical
namespace FieldColor

open Spin WindingBand IsingBand

theorem remove_power {x z C : ℝ} (hz : 0 < z)
    (hd : ∀ t : ℕ, 0 < t → x^t ≤ C*t*z^t) : x ≤ z := by
  by_contra! h
  have hx := hz.trans h
  have hp := (tendsto_self_mul_const_pow_of_lt_one (by positivity : 0 ≤ z/x)
    ((div_lt_one hx).mpr h)).const_mul C
  rw [mul_zero] at hp
  obtain ⟨t,ht,he⟩ := ((eventually_gt_atTop (0:ℕ)).and (hp.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1)))).exists
  change C*(t*(z/x)^t) < 1 at he
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,div_lt_one (by positivity)] at he
  linarith [hd t ht]

theorem mode_log {x u : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1) (hu : x ≤ u) :
    x ≤ 2*log (1+u) := by
  have hp : 0 < 1+x := by positivity
  have he := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at he
  have hv : (1+x)⁻¹ ≤ 1-x/2 := by
    rw [inv_le_iff_one_le_mul₀ hp]; nlinarith
  linarith [log_le_log hp (add_le_add_right hu 1)]

variable {n : ℕ} [NeZero n] {k h l : ℝ} {e : WindingBand.Grid n} {S : Spectrum n}


/-- Every centered eigenvalue, including modes with zero spin overlap. -/
theorem gap (hk : 0 ≤ k) (hh : h ≠ 0) (hn : 3 ≤ n) (D : Data k h e l S)
    (i : S.Mode) (hi : i ∈ S.modes) : S.val i ≤ exp (-2*|h|) := by
  apply remove_power (C:=8*(n:ℝ)^2/(1-exp (-2*|h|))) (exp_pos _)
  intro t ht
  have hb : S.val i ^ t ≤ S.trace t :=
    single_le_sum (f:=fun j => S.val j ^ t) (fun j hj => pow_nonneg (S.nonneg j hj) _) hi
  have ha := mode_log (pow_nonneg (S.nonneg i hi) t) (pow_le_one₀ (S.nonneg i hi) (D.le_one i hi)) hb
  apply ha.trans
  apply le_trans (mul_le_mul_of_nonneg_left (log_trace hk hh hn D ht) (by norm_num : (0:ℝ) ≤ 2))
  exact le_of_eq (by ring)

theorem finite_gap (hk : 0 < k) (hh : h ≠ 0) (hn : 3 ≤ n) (g : WindingBand.Grid n) :
    ∃ l S, Data k h g l S ∧ ∀ i ∈ S.modes, S.val i ≤ exp (-2*|h|) := by
  obtain ⟨l,S,hD⟩ := data_exists hn hk h g
  exact ⟨l,S,hD,gap hk.le hh hn hD⟩
end FieldColor
#print axioms FieldColor.remove_power
#print axioms FieldColor.mode_log
#print axioms FieldColor.gap
#print axioms FieldColor.finite_gap
