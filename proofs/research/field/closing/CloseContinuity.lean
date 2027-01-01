import RenewDirection
import FieldEstimator

/-! Uniform finite-volume continuity, inherited by the bulk limit.
The estimate counts each of the three positive bond directions once.
The couplings and fields in this continuity theorem can have either sign. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open FieldGlue.Box FieldTower IsingBand WindingBand
open scoped Classical
variable {κ k a b : ℝ} {n : ℕ}

theorem spin_difference (a b : ℝ) (s : Bool) :
    a * spin s - b * spin s ≤ |a-b| := by
  cases s
  · simpa [spin,add_comm] using neg_le_abs (a-b)
  simpa [spin] using le_abs_self (a-b)

theorem spin_pair_difference (a b : ℝ) (s t : Bool) :
    a * spin s * spin t - b * spin s * spin t ≤ |a-b| := by
  cases s <;> cases t <;> simp only [spin,ite_true,Bool.false_eq_true,ite_false,
    mul_one,mul_neg,neg_neg] <;> linarith [neg_le_abs (a-b),le_abs_self (a-b)]

theorem cube_field_comparison [NeZero n] (κ k a b : ℝ) :
    log (lattice n (0:Mom n) κ a).Z - log (lattice n (0:Mom n) k b).Z ≤
      (n:ℝ)^3 * (|a-b| + 3*|κ-k|) := by
  let G := lattice n (0:Mom n) κ a
  let H := lattice n (0:Mom n) k b
  let C := (n:ℝ)^3 * (|a-b| + 3*|κ-k|)
  have hw (s : Spin (Pt n n n)) : G.weight s ≤ H.weight s * exp C := by
    rw [Graph.weight_exp,Graph.weight_exp,←exp_add,exp_le_exp]
    have hv := sum_le_sum (s:=univ) fun v _ => spin_difference a b (s v)
    have he := sum_le_sum (s:=univ) fun i _ =>
      spin_pair_difference κ k (s (G.src i)) (s (G.dst i))
    have hc : Fintype.card (Edge n n n) = n*n*n*3 := by
      change Fintype.card (Pt n n n × Fin 3) = _
      rw [Fintype.card_prod,FieldGlue.Box.card,Fintype.card_fin]
    rw [sum_sub_distrib,sum_const,card_univ,FieldGlue.Box.card,nsmul_eq_mul] at hv
    rw [sum_sub_distrib,sum_const,card_univ,hc,nsmul_eq_mul] at he
    push_cast at hv he
    change (∑ v, a * spin (s v)) + (∑ i, κ * spin (s (G.src i)) * spin (s (G.dst i))) ≤
      (∑ v, b * spin (s v)) + (∑ i, k * spin (s (G.src i)) * spin (s (G.dst i))) + C
    unfold C
    linarith only [hv,he]
  have hz : G.Z ≤ H.Z * exp C := by
    rw [Graph.Z,Graph.Z,sum_mul]
    exact sum_le_sum fun s _ => hw s
  have hl := log_le_log G.Z_pos hz
  rw [log_mul H.Z_pos.ne' (exp_pos _).ne',log_exp,add_comm] at hl
  exact sub_le_iff_le_add.mpr hl

theorem finite_comparison (κ k a b : ℝ) (hn : 3 ≤ n) :
    base κ a n - base k b n ≤ |a-b| + 3*|κ-k| := by
  let _ : NeZero n := ⟨by omega⟩
  have hm : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h := cube_field_comparison (n:=n) κ k a b
  rw [shift_Z hn,shift_Z hn,unshifted,unshifted,mul_comm] at h
  simp only [base,TransferBridge.base,NeZero.ne n,↓reduceDIte,Spin.cubePressure,←sub_div]
  exact (div_le_iff₀ (by positivity)).mpr h

theorem bulk_comparison (κ k a b : ℝ) :
    FieldTower.bulk κ a - FieldTower.bulk k b ≤ |a-b| + 3*|κ-k| := by
  apply le_of_tendsto ((converges κ a).sub (converges k b))
  exact (eventually_ge_atTop 3).mono fun _ hn => finite_comparison κ k a b hn

theorem bulk_distance (κ k a b : ℝ) :
    |FieldTower.bulk κ a - FieldTower.bulk k b| ≤ |a-b| + 3*|κ-k| := by
  rw [abs_le]
  refine ⟨?_,bulk_comparison κ k a b⟩
  have h := bulk_comparison k κ b a
  rw [abs_sub_comm b a,abs_sub_comm k κ] at h
  linarith only [h]

theorem bulk_field_continuous (κ : ℝ) : Continuous (FieldTower.bulk κ) := by
  apply Metric.continuous_iff.mpr
  intro a ε hε
  refine ⟨ε,hε,?_⟩
  intro b hb
  rw [Real.dist_eq] at hb ⊢
  exact lt_of_le_of_lt (by simpa using bulk_distance κ κ b a) hb

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.finite_comparison
#print axioms FieldParity.Local.Zero.bulk_distance
#print axioms FieldParity.Local.Zero.bulk_field_continuous
