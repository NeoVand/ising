import GlueSeam

/-! Sum the edge variables after gluing. The only surplus factor comes
from counting the distinct endpoint vertices once in the ring. -/
noncomputable section
namespace FieldGlue
open Finset FieldParity
open scoped Classical
variable {M : ℕ} [NeZero M] {X E : Fin M → Type}
variable [∀ i, Fintype (X i)] [∀ i, Fintype (E i)]

omit [NeZero M] in
theorem vertices (X : Fin M → Type) [∀ i, Fintype (X i)] :
    (∑ i, Fintype.card (Piece (X i))) = Fintype.card (Node X) + Fintype.card (Fin M) := by
  simp only [Piece,Node,Fintype.card_sigma,Fintype.card_option,sum_add_distrib,sum_const,
    card_univ,nsmul_eq_mul,mul_one,Nat.cast_id]

theorem coefficient (G : Cycle X E) (a : Charge (ArcE E)) :
    internal (Fintype.card (Node X)) (edgeWt (glue G) a) =
      2 * ∏ i, internal (Fintype.card (Piece (X i))) (edgeWt (G i) (charges a i)) := by
  apply circle _ _ _ _ (vertices X)
  unfold edgeWt
  rw [Fintype.prod_sigma]
  rfl

set_option maxHeartbeats 600000 in
theorem internal_sum (G : Cycle X E) {f : ArcE E → Bool} (hf : Winding G f) :
    oddMass (glue G) f = 2 * ∏ i, openMass (G i) (start _) (stop _) := by
  unfold oddMass openMass
  rw [Fintype.prod_sum,mul_sum]
  let e : Charge (ArcE E) ≃ (∀ i, Charge (E i)) := Equiv.piCurry (fun i (_ : E i) => State)
  symm
  rw [← Equiv.sum_comp e]
  symm
  refine sum_congr (by ext; simp) ?_
  intro a _
  rw [prod_ite_zero]
  simp only [mem_univ,true_implies]
  change (if ringState (glue G) a f then _ else _) =
    2 * (if ∀ i, openState (G i) (charges a i) (start _) (stop _) then _ else _)
  rw [ring_iff hf]
  split
  · exact coefficient G a
  · rw [mul_zero]

end FieldGlue
#print axioms FieldGlue.vertices
#print axioms FieldGlue.coefficient
#print axioms FieldGlue.internal_sum

