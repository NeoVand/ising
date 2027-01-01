import ZeroExact
import RenewFold
import RenewSharpUniform
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open WindingBand IsingBand
open TilePressure (axis)
variable {κ b : ℝ} {r n : ℕ} [NeZero n] {e : Grid n} {l : ℝ} {S : Spectrum n}

theorem from_shell (hk : 0 < κ) (hn : 2*(r+2) < n) (D : Data κ 0 e l S)
    (i : S.Mode) (hi : i ∈ S.modes) : S.val i ≤ exp (-shellEstimate κ r) := by
  rcases lt_or_ge 0 (shellEstimate κ r) with h|h
  · have hf : fast κ (shellEstimate κ r) r := by
      rw [fast,shellEstimate,neg_div,neg_neg,div_mul_cancel₀ _ (by positivity),
        exp_log (shell_positive hk r)]
    exact fast_gap hk.le h hf hn D i hi
  exact (D.le_one _ hi).trans (one_le_exp_iff.mpr (neg_nonneg.mpr h))

theorem into_shell (hk : 0 < κ) (hn : 2*(2*(r+1)+1) < n) (D : Data κ 0 e l S)
    (hb : shellEstimate κ r + shellWidth r < b) :
    ∃ i ∈ S.modes, exp (-b) < S.val i := by
  let F := ∑ z ∈ shell r, test κ r z
  have h : (24*((r:ℝ)+1)^2+2) * exp (-b)^(r+1) < F := by
    rw [←exp_nat_mul,←log_lt_log_iff (by positivity) (show 0 < F from shell_positive hk r),
      log_mul (by positivity) (exp_pos _).ne',log_exp]
    rw [shellEstimate,shellWidth,←add_div,div_lt_iff₀ (by positivity)] at hb
    unfold F
    push_cast
    linarith
  have hz : ∃ z ∈ shell r, exp (-b)^(r+1) < test κ r z := by
    by_contra! hc
    have ht := sum_le_sum hc
    rw [sum_const,nsmul_eq_mul,shell_card] at ht
    push_cast at ht
    exact h.not_ge ht
  obtain ⟨z,hz,hu⟩ := hz
  apply segment_rate hk (show 0 < 2*(r+1) by omega) le_rfl hn _ D
  apply lt_of_lt_of_le _ (fold_mark hk hz)
  rw [Nat.mul_comm 2,pow_mul]
  exact pow_lt_pow_left₀ hu (by positivity) (by norm_num : 2 ≠ 0)

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.from_shell
#print axioms FieldParity.Local.Zero.into_shell
