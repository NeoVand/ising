import ZeroFieldGap
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open WindingBand IsingBand FieldGlue.Box
variable {κ h h' r l l' : ℝ} {n : ℕ} [NeZero n] {e e' : Grid n} {S T : Spectrum n}

open Spin

theorem partition_rises (hk : 0 ≤ κ) (hh : 0 ≤ h) (hu : h ≤ h')
    {t : ℕ} [NeZero t] (w : Plane n n) :
    (lattice t w κ h).Z ≤ (lattice t w κ h').Z := by
  let G := lattice t w κ h
  have he := independent_ratio G (fun _ => hk) (fun _ => hh) (fun _ => h') (fun _ => hu)
  apply he.trans
  apply mul_le_of_le_one_left (lattice t w κ h').Z_pos.le
  apply prod_le_one₀
  · exact fun _ _ => (div_pos (cosh_pos _) (cosh_pos _)).le
  exact fun _ _ => (div_le_one (cosh_pos _)).mpr (cosh_le_cosh.mpr
    (show |h| ≤ |h'| by rw [abs_of_nonneg hh,abs_of_nonneg (hh.trans hu)]; exact hu))

def perronCost (n : ℕ) (l l' : ℝ) := cylinderPressure n l - cylinderPressure n l'

def countCost (n : ℕ) [NeZero n] :=
  log (Fintype.card (Finset (Mom n))) / (n:ℝ)^2

theorem trace_slope (hn : 3 ≤ n) (D : Data κ h e l S) (F : Data κ h' e' l' T)
    {t : ℕ} [NeZero t] :
    let G := lattice t (0:Mom n) κ h
    let H := lattice t (0:Mom n) κ h'
    (log G.Z - log H.Z) / ((n:ℝ)^2) ≤
      countCost n + (t:ℝ) * perronCost n l l' := by
  dsimp only
  have hu : 0 < 1+S.trace t := by linarith [S.trace_nonneg t]
  have hv : 0 < 1+T.trace t := by linarith [T.trace_nonneg t]
  have hb := log_le_log hu (D.trace_size t)
  have ht := log_nonneg (show 1 ≤ 1+T.trace t by linarith [T.trace_nonneg t])
  rw [shift_Z hn,shift_Z hn,unshifted,unshifted,D.Z,F.Z,
    log_mul (pow_pos D.pos _).ne' hu.ne',log_mul (pow_pos F.pos _).ne' hv.ne',
    log_pow,log_pow,countCost,perronCost,cylinderPressure,cylinderPressure,
    ←sub_div,←mul_div_assoc,←add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [hb,ht]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.partition_rises
#print axioms FieldParity.Local.Zero.trace_slope
