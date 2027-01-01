import ZeroResults
import RenewMoment
import SlabUniformDelete
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

variable {κ c h : ℝ} {r : ℕ}

theorem Control.sources [Fintype V] [Fintype E] [ed : DecidableEq E]
    {G : Graph V E} (ht : Control G c) (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v) :
    FiniteTail G c := by
  rw [show ed = (fun u v : E => Classical.propDecidable (u = v)) from Subsingleton.elim _ _] at ht
  exact fun U W v s => (from_large G hk hh U W v s).trans (ht U W v s)

theorem Certificate.thinned (C : Certificate κ c r) (hk : 0 ≤ κ) (hh : 0 ≤ h)
    (Ω : Finset Cubic) (S : Finset (Ω × Ω)) : Control (onSet (boxNet h (cubicK κ) Ω) S) c := by
  let G := boxNet h (cubicK κ) Ω
  have hu (i) : 0 ≤ G.K i := cubic_pos hk i.1.val i.2.val
  apply C.box Ω (onSet G S).K (onK G hu S) _ h hh
  intro e
  change (if e ∈ S then G.K e else 0) ≤ G.K e
  split
  · exact le_rfl
  exact hu e

theorem Certificate.local_error (C : Certificate κ c r) (hk : 0 ≤ κ) (hh : 0 ≤ h)
    {m d : ℕ} {A : Finset Cubic} (ha : ∀ y ∈ A, radius y + d ≤ m) :
    0 ≤ bulk h (cubicK κ) A - momentAt h (cubicK κ) A (cube m) ∧
    bulk h (cubicK κ) A - momentAt h (cubicK κ) A (cube m) ≤
      (faces m).card * edgeCost c d := cube_bound (C.thinned hk hh) hk hh ha

theorem Certificate.moment (C : Certificate κ c r) (hk : 0 ≤ κ) (hh : 0 ≤ h)
    {x : Cubic} (hx : x ≠ 0) :
    Summable (fun z : Source x => exp ((c/2)*z.val.sites.card) * z.val.weight κ h) ∧
    (∑' z : Source x, exp ((c/2)*z.val.sites.card) * z.val.weight κ h) ≤ 1 + exp (1-c/2) :=
  bulk_size_moment hk hh hx C.pos fun Λ =>
    (C.free_control hk hh Λ).sources (fun e => cubic_pos hk e.1.val e.2.val) (fun _ => hh)

theorem Certificate.exterior (C : Certificate κ c r) (hk : 0 ≤ κ) (hh : 0 ≤ h)
    {A B : Finset Cubic} {s : ℤ} {L : ℝ}
    (ha : ∀ v ∈ A, v 0 ≤ s) (hb : ∀ v ∈ B, s < v 0)
    (hl : Screen.profile c (A ∪ B) s ≤ L) :
    tau κ h (A ∪ B) ≤ tau κ h A * tau κ h B * exp (Screen.loss κ c (6*L)) :=
  Screen.split_tau (C.thinned hk hh) C.pos.le hk hh ha hb hl

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.Control.sources
#print axioms FieldParity.Local.Zero.Certificate.thinned
#print axioms FieldParity.Local.Zero.Certificate.local_error
#print axioms FieldParity.Local.Zero.Certificate.moment
#print axioms FieldParity.Local.Zero.Certificate.exterior
