import SlabTorusGap
import SlabConverseTube

/-! A positive-field obstruction with a finite, free-boundary input. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open FieldGlue.Box WindingBand IsingBand
open TilePressure (axis)
open scoped Classical Fin.CommRing

def freeTrial (κ h : ℝ) (d m : ℕ) :=
  CAt h (cubicK κ) (d • axis 0) 0 (cube (2*m)) - 2*((sides (2*m)).card * cost h m)

variable {κ h b : ℝ} {d m n t : ℕ} [NeZero n] [NeZero t]

theorem trial_error (hk : 0 ≤ κ) (hh : 0 ≤ h) (hd : d < m) :
    let D := C h (cubicK κ) (d • axis 0) 0 - freeTrial κ h d m
    0 ≤ D ∧ D ≤
      4*((sides (2*m)).card * cost h m) := by
  have hr := axis_radius d
  have hz : radius 0 = 0 := by simp [radius]
  have he := covariance_error hk hh (r:=2*m) (d:=m) (x:=d • axis 0) (y:=0)
    (by omega) (by omega)
  intro D
  unfold D freeTrial
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2]

theorem trial_persists (hk : 0 ≤ κ) (hh : 0 ≤ h) (hd : d < m)
    (hn : 2*(2*m+1) < n) (ht : 2*(2*m+1) < t) (o : Pt t n n) :
    freeTrial κ h d m ≤ (lattice t (0:Mom n) κ h).covariance
      (torusMove 0 o (d • axis 0)) o := by
  have hr := axis_radius d
  have hz : radius 0 = 0 := by simp [radius]
  have hc := torus_free_cov ht hn hn 0 o hk hh (d:=m) (x:=d • axis 0) (y:=0)
    (by omega) (by omega) (cost_pos h m).le (by_field _ (fun _ => hk) hh (fun _ => le_rfl) m)
  rw [move_zero] at hc
  unfold freeTrial
  linarith only [(abs_le.mp hc).1]

theorem trial_detects (hk : 0 < κ) (hh : 0 < h) :
    lengthRate hk hh.le (axis 0) < b ↔
      ∃ d m : ℕ, 0 < d ∧ d < m ∧ exp (-b)^d < freeTrial κ h d m := by
  constructor
  · intro hb
    obtain ⟨d,hd,hv⟩ :=
      ((eventually_gt_atTop (0:ℕ)).and
        ((inverse_length hk hh.le (axis 0)).eventually (gt_mem_nhds hb))).exists
    let x := d • axis 0
    have hp : 0 < C h (cubicK κ) x 0 := (physicalCorrelation hk hh.le).pos x
    have hu : exp (-b)^d < C h (cubicK κ) x 0 := by
      rw [←exp_nat_mul,←lt_log_iff_exp_lt hp]
      change -log (C h (cubicK κ) x 0) / d < b at hv
      rw [div_lt_iff₀ (by exact_mod_cast hd : 0 < (d:ℝ))] at hv
      linarith
    obtain ⟨m,hm,he⟩ := ((eventually_gt_atTop d).and (field_small hh
      (show 0 < (C h (cubicK κ) x 0 - exp (-b)^d)/4 by linarith))).exists
    refine ⟨d,m,hd,hm,?_⟩
    unfold x at he
    linarith only [he,(trial_error hk.le hh.le hm).2]
  rintro ⟨d,m,hd,hm,ht⟩
  have he := (trial_error hk.le hh.le hm).1
  have hp := ht.trans_le ((le_of_sub_nonneg he).trans
    (upper_from_rate hk hh.le (d • axis 0)))
  rw [rate_scale,←exp_nat_mul,exp_lt_exp] at hp
  have hn : 0 < (d:ℝ) := by exact_mod_cast hd
  apply lt_of_mul_lt_mul_left _ hn.le
  linarith

theorem finite_field_obstruction (hk : 0 ≤ κ) (hh : 0 ≤ h) (hd : 0 < d) (hm : d < m)
    (hn : 2*(2*m+1) < n) (hq : exp (-b)^d < freeTrial κ h d m)
    {e : Grid n} {l : ℝ} {S : Spectrum n} (D : Data κ h e l S) :
    ∃ i ∈ S.modes, exp (-b) < S.val i := by
  apply exceeds_of_covariance D hq
  filter_upwards [eventually_gt_atTop (2*m+1)] with k hk'
  have ha := Nat.le_mul_of_pos_left k hd
  apply cov_transfer_floor hk (by omega) hd (by omega) (le_trans (by positivity) hq.le)
  intro t _ ht
  exact trial_persists hk hh hm hn (by omega)

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.trial_detects
#print axioms FieldParity.Local.Zero.finite_field_obstruction

