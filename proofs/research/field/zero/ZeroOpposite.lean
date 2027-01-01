import ZeroSquare
import CloseHalf
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open FieldGlue.Box
variable {t n m r : ℕ} [NeZero t] [NeZero n] [NeZero m] {κ b : ℝ}

theorem contact_opposite (hk : 0 ≤ κ) (hb : 0 ≤ b) (hf : fast κ b r)
    (ht : 2*(r+2) < t) (hn : 2*(r+2) < n) (hm : 2*(r+2) < m) (w : Plane n m)
    (x y : Pt t n m) (hx : x.1.val = 0) (hy : y.1.val = t/2) :
    avg (lattice t w κ 0) (pair x y) ≤ exp (b*((r:ℝ)+1-((t/2-1:ℕ):ℝ))) := by
  let P := periodic κ w (show 2 < t by omega) (show 2 < n by omega) (show 2 < m by omega)
  have he : P.clear (r+2) := periodic_clear κ w ht hn hm (by omega) (by omega) (by omega)
  apply remote hk (fun _ => rfl) (fun _ => hk) P.growth (P.decode he) hb hf
  intro h
  obtain ⟨u,hu,hv⟩ := P.inside.mp h
  have hz := half_far w x y hx hy u hv
  rw [cube_mem,radius] at hu
  omega

theorem opposite (hk : 0 ≤ κ) (hb : 0 ≤ b) (hf : fast κ b r)
    (ht : 2*(r+2) < t) (hn : 2*(r+2) < n) (hm : 2*(r+2) < m) (w : Plane n m) :
    1 - (lattice t w κ 0).coverZ (FieldGlue.Box.cut t n m) / (lattice t w κ 0).Z^2 ≤
      ((n:ℝ)*m)^2 * exp (b*(2*r+5)) * exp (-b)^t := by
  let F := lattice t w κ 0
  let I := Plane n m × Plane n m
  let x : I → Pt t n m := fun i => (0,i.1)
  let y : I → Pt t n m := fun i => (⟨t/2,by omega⟩,i.2)
  have hu := squares F (fun _ => hk) (fun _ => le_rfl) (f:=FieldGlue.Box.cut t n m) x y
    (fun a he ho => by
      obtain ⟨⟨i,v⟩,⟨j,u⟩,hi,hj,hv⟩ := half_cross w a he ho
      have h₁ : i = 0 := Fin.ext hi
      have h₂ : j = ⟨t/2,by omega⟩ := Fin.ext hj
      rw [h₁,h₂] at hv
      exact ⟨(v,u),hv⟩)
    (fun i => contact_opposite hk hb hf ht hn hm w (x i) (y i) rfl rfl)
  apply hu.trans
  rw [show Fintype.card I = (n*m)^2 by simp [I,Plane,sq],Nat.cast_pow,Nat.cast_mul,
    mul_assoc,←exp_nat_mul,←exp_nat_mul,←exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  have he : (t:ℝ) ≤ 2*((t/2-1:ℕ):ℝ)+3 := by exact_mod_cast (show t ≤ 2*(t/2-1)+3 by omega)
  push_cast
  linarith only [mul_le_mul_of_nonneg_left he hb]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.contact_opposite
#print axioms FieldParity.Local.Zero.opposite
