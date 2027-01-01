import ZeroClosingRate
import SlabTorusGap
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open FieldTower FieldGlue.Box WindingBand IsingBand IsingTower
open TilePressure (axis)
variable {κ h a b d : ℝ} {n : ℕ}

theorem physical_obstruction (hk : 0 < κ) (hh : 0 ≤ h) :
    obstructs κ h (lengthRate hk hh (axis 0)) := by
  rcases hh.eq_or_lt with he|he
  · subst h
    exact fun _ hb => visibility hk hb
  exact fun _ hb => field_obstruction hk he hb

theorem physical_floor (hk : 0 < κ) (hh : 0 ≤ h)
    (hb : lengthRate hk hh (axis 0) < b) :
    ∀ᶠ n : ℕ in atTop, exp (-b*n) ≤ base κ h n - FieldTower.bulk κ h :=
  field_lower hk hh (physical_obstruction hk hh) hb

theorem proposed_rates (hk : 0 < κ) (hh : 0 < h)
    (H : rect_bound κ h (lengthRate hk hh.le (axis 0))) :
    let m := lengthRate hk hh.le (axis 0)
    Tendsto (fun n : ℕ => -log (base κ h n - FieldTower.bulk κ h)/n) atTop (𝓝 m) ∧
    ∀ a < m, ∀ b > m, ∀ᶠ n in atTop, ∃ (_inst : NeZero n) (l : ℝ) (S : Spectrum n),
      Data κ h (physicalGrid n) l S ∧ (∀ i ∈ S.modes, S.val i ≤ exp (-a)) ∧
        ∃ j ∈ S.modes, exp (-b) < S.val j := by
  have hd := rate_strict hk hh.le hh (x:=axis 0)
    (by intro h; have he := congrFun h 0; simp [axis] at he)
  refine ⟨limit_of_rectangle hk hh.le hd H (physical_obstruction hk hh.le),?_⟩
  intro a ha b hb
  filter_upwards [eventually_ge_atTop (3:ℕ),gap_of_rectangle hk hh.le hd H ha,
    field_obstruction hk hh hb] with n hn hu hl
  have hi : NeZero n := ⟨by omega⟩
  obtain ⟨l,S,D⟩ := data_exists hn hk h (physicalGrid n)
  exact ⟨hi,l,S,D,hu D,hl D⟩

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.physical_obstruction
#print axioms FieldParity.Local.Zero.physical_floor
#print axioms FieldParity.Local.Zero.proposed_rates
