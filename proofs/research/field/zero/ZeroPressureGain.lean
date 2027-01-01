import ZeroTorusPenalty
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open WindingBand IsingBand FieldGlue.Box
variable {κ h h' r l l' : ℝ} {n : ℕ} [NeZero n] {e e' : Grid n} {S T : Spectrum n}

open Spin
theorem finite_gain (hk : 0 ≤ κ) (hh : 0 ≤ h) (hu : h ≤ h')
    {t : ℕ} [NeZero t] :
    (t:ℝ) * log (cosh h'/cosh h) ≤
      (log (lattice t (0:Mom n) κ h').Z - log (lattice t (0:Mom n) κ h).Z) / (n:ℝ)^2 := by
  let G := lattice t (0:Mom n) κ h
  let H := lattice t (0:Mom n) κ h'
  have he : G.Z ≤ (cosh h/cosh h')^(t*n*n) * H.Z := by
    have hp := independent_ratio G (fun _ => hk) (fun _ => hh) (fun _ => h') (fun _ => hu)
    change G.Z ≤ (∏ _ : Pt t n n, cosh h / cosh h') * H.Z at hp
    rwa [prod_const,card_univ,FieldGlue.Box.card] at hp
  have hw := log_le_log G.Z_pos he
  rw [log_mul (pow_pos (div_pos (cosh_pos _) (cosh_pos _)) _).ne' H.Z_pos.ne',
    log_pow,log_div (cosh_pos _).ne' (cosh_pos _).ne'] at hw
  push_cast at hw
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rw [le_div_iff₀ (by positivity),log_div (cosh_pos _).ne' (cosh_pos _).ne']
  change _ ≤ log H.Z - log G.Z
  linarith only [hw]

theorem cylinder_gain (hk : 0 ≤ κ) (hh : 0 ≤ h) (hu : h ≤ h') (hn : 3 ≤ n)
    (D : Data κ h e l S) (F : Data κ h' e' l' T) :
    log (cosh h'/cosh h) ≤ cylinderPressure n l' - cylinderPressure n l := by
  by_contra! he
  obtain ⟨t,ht⟩ := exists_nat_gt (countCost n /
    (log (cosh h'/cosh h) - (cylinderPressure n l' - cylinderPressure n l)))
  let k := t+1
  have hv : countCost n < (k:ℝ) *
      (log (cosh h'/cosh h) - (cylinderPressure n l' - cylinderPressure n l)) :=
    (div_lt_iff₀ (sub_pos.mpr he)).mp
      (ht.trans (by exact_mod_cast Nat.lt_succ_self t : (t:ℝ) < k))
  have hd := (finite_gain (t:=k) (n:=n) hk hh hu).trans (trace_slope hn F D)
  unfold perronCost at hd
  linarith only [hd,hv]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.finite_gain
#print axioms FieldParity.Local.Zero.cylinder_gain
