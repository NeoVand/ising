import ZeroGap
import ZeroOpposite
import RenewSharp
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open WindingBand IsingBand FieldGlue.Box
open TilePressure (axis)
variable {κ b : ℝ} {n r : ℕ} [NeZero n]

theorem fast_gap (hk : 0 ≤ κ) (hb : 0 < b) (hf : fast κ b r) (hn : 2*(r+2) < n)
    {e : Grid n} {l : ℝ} {S : Spectrum n} (D : Data κ 0 e l S)
    (i : S.Mode) (hi : i ∈ S.modes) : S.val i ≤ exp (-b) := by
  let K := ((n:ℝ)*n)^2 * exp (b*(2*r+5))
  have ha := (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-b)).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr hb))).const_mul K
  rw [mul_zero] at ha
  apply root_test (K:=2*K) (exp_pos _)
  filter_upwards [eventually_gt_atTop (2*(r+2)),ha.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with t ht hu
  have : NeZero t := ⟨by omega⟩
  have hz := opposite hk hb.le hf ht hn hn 0
  rw [square_deficit (by omega),D.at_zero] at hz
  have hs : S.val i ^ t ≤ S.trace t :=
    single_le_sum (f:=fun j => S.val j ^ t) (fun j hj => pow_nonneg (S.nonneg j hj) _) hi
  rw [mul_assoc]
  exact hs.trans (small_trace (S.trace_nonneg _) (D.trace_doubling _) hu.le hz)

/-- The rate can be chosen arbitrarily close to the physical axial rate. -/
theorem all_modes (hk : 0 < κ) (hb : 0 < b) (hm : b < lengthRate hk (le_refl 0) (axis 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {e : Grid n} {l : ℝ} {S : Spectrum n},
      Data κ 0 e l S → ∀ i ∈ S.modes, S.val i ≤ exp (-b) := by
  obtain ⟨R,hR⟩ := (sharp_pass hk hm).exists
  filter_upwards [eventually_gt_atTop (2*(R+2))] with m hw
  intro _ e l S D
  exact fast_gap hk.le hb hR hw D

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.fast_gap
#print axioms FieldParity.Local.Zero.all_modes
