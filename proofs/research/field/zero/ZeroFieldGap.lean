import ZeroComparison
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open WindingBand IsingBand FieldGlue.Box
variable {κ h h' r l l' : ℝ} {n : ℕ} [NeZero n] {e e' : Grid n} {S T : Spectrum n}

theorem translated_penalty (hk : 0 ≤ κ) (hh : 0 ≤ h) (hu : h ≤ h')
    (hn : 3 ≤ n) {t : ℕ} [NeZero t] (w : Mom n) :
    WindingBand.deficit κ h' t w ≤ (n:ℝ)*n *
      (((cosh h/cosh h')^2)^t * WindingBand.deficit κ h t w) := by
  have hc := compare_cut_factor (t:=t) w hk hh (hh.trans hu)
    (((cosh h/cosh h')^t)^2) (sq_nonneg _) (fun P ht =>
      field_penalty (lattice t w κ h) (fun _ => hk) (fun _ => rfl) hh hu ∅ P ht)
  rw [square_deficit hn,square_deficit hn,←pow_mul,Nat.mul_comm t 2,pow_mul] at hc
  exact hc

theorem field_gap (hk : 0 ≤ κ) (hh : 0 ≤ h) (hu : h ≤ h') (hn : 3 ≤ n)
    (D : Data κ h e l S) (F : Data κ h' e' l' T)
    (hr : 0 ≤ r) (hs : ∀ i ∈ S.modes, S.val i ≤ r) (j : T.Mode) (hj : j ∈ T.modes) :
    T.val j ≤ (cosh h/cosh h')^2*r := by
  refine gap_convert D F (pow_pos (div_pos (cosh_pos _) (cosh_pos _)) _)
    (by positivity : 0 ≤ (n:ℝ)*n) ?_ hr hs j hj
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  have : NeZero t := ⟨by omega⟩
  exact translated_penalty hk hh hu hn _

theorem thermal_gap (hk : 0 < κ) (hh : 0 ≤ h) {a : ℕ} (hn : 2*(a+2) < n)
    (D : Data κ h e l S) (i : S.Mode) (hi : i ∈ S.modes) :
    S.val i ≤ exp (-shellEstimate κ a) / cosh h ^ 2 := by
  obtain ⟨p,U,H⟩ := data_exists (by omega : 3 ≤ n) hk 0 (physicalGrid n)
  apply (field_gap hk.le le_rfl hh (by omega) H D (exp_pos _).le (from_shell hk hn H) i hi).trans
  rw [cosh_zero,div_pow,one_pow,div_mul_eq_mul_div,one_mul]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.translated_penalty
#print axioms FieldParity.Local.Zero.field_gap
#print axioms FieldParity.Local.Zero.thermal_gap
