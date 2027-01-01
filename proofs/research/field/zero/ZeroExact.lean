import ZeroSqueeze
import SlabConverseGap
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open FieldTower WindingBand IsingBand IsingTower
open TilePressure (axis)
variable {κ b : ℝ} {d R n : ℕ} [NeZero n]

theorem segment_rate (hk : 0 < κ) (hd : 0 < d) (hR : d ≤ R) (hn : 2*(R+1) < n)
    (h : exp (-b)^d < momentAt 0 (cubicK κ) (pair (d • axis 0) 0) (cube R))
    {e : Grid n} {l : ℝ} {S : Spectrum n} (D : Data κ 0 e l S) :
    ∃ i ∈ S.modes, exp (-b) < S.val i := by
  apply obstruction D h
  filter_upwards [eventually_gt_atTop (R+1)] with k hk'
  have hdk := Nat.le_mul_of_pos_left k hd
  exact segments hk.le hd hR hn (by omega) (by omega)

theorem visibility (hk : 0 < κ) (hb : axial hk < b) : seen κ b := by
  obtain ⟨d,L,hd,L₁,h⟩ := trial hk hb
  filter_upwards [eventually_gt_atTop (2*(L+1))] with n hn
  intro _ e l S D
  exact segment_rate hk hd L₁ hn h D

theorem exact_rates (hk : 0 < κ) :
    Tendsto (fun n : ℕ => -log (base κ 0 n - FieldTower.bulk κ 0) / n) atTop
      (𝓝 (lengthRate hk (le_refl 0) (axis 0))) ∧
    (∀ᶠ n in atTop, 0 < base κ 0 n - FieldTower.bulk κ 0) ∧
    ∀ a < axial hk, ∀ b > axial hk, ∀ᶠ n in atTop, Section κ a b n := by
  obtain ⟨hp,hs⟩ := rates_of_seen hk (fun _ => visibility hk)
  refine ⟨hp.limit,?_,hs⟩
  filter_upwards [hp.2 (axial hk + 1) (by linarith)] with n hn
  exact lt_of_lt_of_le (scale_pos _ _) hn

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.segment_rate
#print axioms FieldParity.Local.Zero.visibility
#print axioms FieldParity.Local.Zero.exact_rates
