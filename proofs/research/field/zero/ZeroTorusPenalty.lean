import ZeroTraceSlope
import RenewTrans
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open WindingBand IsingBand FieldGlue.Box
variable {κ h h' r l l' : ℝ} {n : ℕ} [NeZero n] {e e' : Grid n} {S T : Spectrum n}


theorem torus_penalty (hk : 0 ≤ κ) (hh : 0 ≤ h) (hu : h ≤ h') (hn : 3 ≤ n)
    (D : Data κ h e l S) (F : Data κ h' e' l' T) {t : ℕ} [NeZero t]
    (A : Finset (Pt t n n)) (ha : t ≤ A.card) :
    let G := lattice t (0:Mom n) κ h
    let H := lattice t (0:Mom n) κ h'
    (exterior G (fun _ => h') A).Z / H.Z ≤
      exp (countCost n + (t:ℝ) * perronCost n l l') := by
  let G := lattice t (0:Mom n) κ h
  let H := lattice t (0:Mom n) κ h'
  have hp := log_le_log G.Z_pos (partition_rises (t:=t) hk hh hu 0)
  have hc := torus_ratio hk hh hu A
  have hd : 0 < (t:ℝ) := by exact_mod_cast NeZero.pos t
  have he := mul_le_mul_of_nonpos_right (show (t:ℝ) ≤ A.card by exact_mod_cast ha)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp)
      (by positivity : 0 ≤ (t:ℝ)*n*n))
  have hv : (t:ℝ) * ((log G.Z - log H.Z) / ((t:ℝ)*n*n)) =
      (log G.Z - log H.Z) / ((n:ℝ)^2) := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    field_simp
  apply (log_le_iff_le_exp (div_pos (exterior G (fun _ => h') A).Z_pos H.Z_pos)).mp
  rw [log_div (exterior G (fun _ => h') A).Z_pos.ne' H.Z_pos.ne']
  exact hc.trans (he.trans (hv.le.trans (trace_slope hn D F)))

theorem seam_increment (hk : 0 ≤ κ) (hh : 0 ≤ h) (hu : h ≤ h') (hn : 3 ≤ n)
    (D : Data κ h e l S) (F : Data κ h' e' l' T) {t : ℕ} [NeZero t] :
    WindingBand.deficit κ h' t (0:Mom n) ≤
      ((n:ℝ)*n * (exp (countCost n))^2) *
        (((exp (perronCost n l l'))^2)^t * WindingBand.deficit κ h t (0:Mom n)) := by
  let G := lattice t (0:Mom n) κ h
  have hf := compare_cut_factor (t:=t) (0:Mom n) hk hh (hh.trans hu)
    ((exp (countCost n + (t:ℝ) * perronCost n l l'))^2) (sq_nonneg _) (fun P ht =>
      source_penalty G (fun _ => hk) (fun _ => hh) (fun _ => h') (fun _ => hu) ∅ P
        (fun a ha => torus_penalty hk hh hu hn D F a.1 (ht a ha)))
  rw [square_deficit hn,square_deficit hn,exp_add,exp_nat_mul,mul_pow,←pow_mul,
    Nat.mul_comm t 2,pow_mul] at hf
  apply hf.trans_eq
  ring

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.torus_penalty
#print axioms FieldParity.Local.Zero.seam_increment
