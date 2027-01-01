import RenewDirectionLift
import RenewTrans
import ZeroTraceSlope

/-! The field penalty for every local two-source component is
governed by the pressure increment in the *same* periodic box. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}
variable {V E : Type} [DecidableEq V]
variable {a d : ℝ} {x : Cubic}
open FieldGlue.Box FieldTower
open scoped Fin.CommRing
variable {n R : ℕ}

def periodC (κ h : ℝ) (x : Cubic) (n : ℕ) : ℝ :=
  if hn : n = 0 then 0 else
    letI : NeZero n := ⟨hn⟩
    (lattice n (0:Plane n n) κ h).covariance (torusMove 0 (0:Pt n n n) x) 0

theorem cube_log [NeZero n] (hn : 3 ≤ n) (κ h : ℝ) :
    base κ h n = log (lattice n (0 : Plane n n) κ h).Z / ((n:ℝ)*n*n) := by
  rw [show (lattice n (0 : Plane n n) κ h).Z = plain n n n κ h from rfl,
    FieldGlue.Box.periodic hn,show (n:ℝ)*n*n = (n:ℝ)^3 by ring]
  simp only [FieldTower.base,TransferBridge.base,NeZero.ne n,↓reduceDIte,Spin.cubePressure]

theorem cube_discount [NeZero n] (hk : 0 ≤ κ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hn : 3 ≤ n) (D : Finset (Pt n n n)) {j : ℕ} (hj : j ≤ D.card) :
    let G := lattice n (0:Plane n n) κ a
    let H := lattice n (0:Plane n n) κ b
    (exterior G (fun _ => b) D).Z / H.Z ≤
      exp (j * (base κ a n - base κ b n)) := by
  let G := lattice n (0:Plane n n) κ a
  let H := lattice n (0:Plane n n) κ b
  have hp : G.Z ≤ H.Z := partition_rises hk ha hab 0
  have hs : log G.Z ≤ log H.Z := log_le_log G.Z_pos hp
  apply (log_le_iff_le_exp (div_pos (exterior G (fun _ => b) D).Z_pos H.Z_pos)).mp
  rw [log_div (exterior G (fun _ => b) D).Z_pos.ne' H.Z_pos.ne',
    cube_log hn,cube_log hn,←sub_div]
  exact (torus_ratio hk ha hab D).trans (mul_le_mul_of_nonpos_right (Nat.cast_le.mpr hj)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (by positivity)))

theorem periodic_field_decay (hk : 0 ≤ κ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hx : x ≠ 0) (hn : 3 ≤ n) (hr : 2*(taxicab x).toNat < n) :
    periodC κ b x n ≤ exp (((taxicab x).toNat+1:ℝ)*(base κ a n - base κ b n))^2 *
      periodC κ a x n := by
  have : NeZero n := ⟨by omega⟩
  let G := lattice n (0:Plane n n) κ a
  let u := torusMove 0 (0:Pt n n n) x
  have hne : u ≠ 0 := by
    intro hu
    apply hx
    exact move_inj 0 (0:Pt n n n) hr hr hr (taxicab_cube (by omega : taxicab x ≤
      ((taxicab x).toNat:ℤ))) (World.origin _) (hu.trans (move_zero _ _).symm)
  simp only [periodC,NeZero.ne n,↓reduceDIte]
  rw [covariance_on_large _ hne (lift_height hr κ b) (lift_separation hr),
    covariance_on_large _ hne (lift_height hr κ a) (lift_separation hr)]
  have hq := source_penalty G (fun _ => hk) (fun _ => ha) (fun _ => b) (fun _ => hab)
    {u,0} (fun z => (taxicab x).toNat + 1 ≤ z.1.card) (fun z hz =>
      cube_discount hk ha hab hn z.1 hz)
  push_cast at hq
  exact hq

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.cube_discount
#print axioms FieldParity.Local.Zero.periodic_field_decay
