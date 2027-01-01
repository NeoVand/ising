import RenewTransField
import CloseTrans

/-! Exterior-field partition ratio on every finite periodic box.
The exponent compares two homogeneous free energies of the same box.
The deleted set is arbitrary. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}
variable {V E : Type} [DecidableEq V]
open FieldGlue.Box
open scoped Fin.CommRing

theorem exterior_transitive [Fintype V] [Fintype E] [AddGroup V]
    (G : Graph V E) (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    (H : V → ℝ) (hu : ∀ v, G.h v ≤ H v)
    (hi : ∀ (U : Finset V) (a : V),
      (raised G (fun v => H v - G.h v) (U.map (Equiv.addRight a).toEmbedding)).Z =
      (raised G (fun v => H v - G.h v) U).Z) (D : Finset V) :
    log (exterior G H D).Z - log (profile G H).Z ≤
      D.card * ((log G.Z - log (profile G H).Z) / (Fintype.card V:ℝ)) := by
  have hf := raised_log_rising G (fun v => H v - G.h v) hk hh
    (fun v => sub_nonneg.mpr (hu v))
  have hs := hf.translate (univ \ D) (fun a => congrArg log (hi _ a))
  rw [raised_empty,profile_eq,← exterior_eq_raised,
    card_sdiff_of_subset (subset_univ D),card_univ,
    Nat.cast_sub (card_le_univ D)] at hs
  have hp : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [← mul_div_assoc,le_div_iff₀ hp]
  linarith only [hs]

theorem torus_ratio {t n : ℕ} [NeZero t] [NeZero n] {h' : ℝ}
    (hk : 0 ≤ κ) (hh : 0 ≤ h) (hu : h ≤ h') (D : Finset (Pt t n n)) :
    let G := lattice t (0 : Plane n n) κ h
    let H := lattice t (0 : Plane n n) κ h'
    log (exterior G (fun _ => h') D).Z - log H.Z ≤
      D.card * ((log G.Z - log H.Z) / ((t:ℝ)*n*n)) := by
  have he := exterior_transitive (lattice t (0 : Plane n n) κ h)
    (fun _ => hk) (fun _ => hh) (fun _ => h') (fun _ => hu)
    (raised_shift κ h (h'-h)) D
  rw [FieldGlue.Box.card,Nat.cast_mul,Nat.cast_mul] at he
  exact he

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.exterior_transitive
#print axioms FieldParity.Local.Zero.torus_ratio
