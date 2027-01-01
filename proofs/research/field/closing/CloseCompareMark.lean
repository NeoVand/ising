import ZeroFiniteGap
import CloseHalf

/-! Resolve the seam flux of one unpinned component using only its
retained internal bond states. This predicate can be tested unchanged
against either of two marked-component laws. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover IsingCover.Graph
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
def markedFlux (f : Mask E) (x : ConeMass.Mark V E) : ℝ :=
  ∏ e, phase (x.2 e) (f e)

omit [Fintype V] [DecidableEq V] in
def markedOdd (f : Mask E) (x : V) (b : ConeMass.Mark V E) : Prop :=
  x ∈ b.1 ∧ markedFlux f b ≠ 1

theorem read_flux (G : Graph V E) (f : Mask E) (x : V) (a : Config V E) :
    markedFlux f (ConeMass.recoverMark G x a) = flux G a f (mark G a (rep G a x)) := by
  rw [flux,Fintype.prod_sum_type]
  have ht : (∏ v : V, phase (a (.inl v))
      (twist f (.inl v) && left G (mark G a (rep G a x)) (.inl v))) = 1 := by
    apply prod_eq_one
    intro v _
    simp [twist,phase,ε]
  rw [ht,one_mul]
  apply prod_congr rfl
  intro e _
  by_cases h : a (.inr e) = none
  · simp [ConeMass.recoverMark,ConeMass.internalMark,h,phase]
  have he := edge_rep G a h
  by_cases hc : rep G a (G.src e) = rep G a x
  · simp [ConeMass.recoverMark,ConeMass.internalMark,ConeMass.masked,twist,left,mark,hc]
  have hd : rep G a (G.dst e) ≠ rep G a x := by rwa [←he]
  simp [ConeMass.recoverMark,ConeMass.internalMark,ConeMass.masked,twist,left,mark,hc,hd,phase,ε]

theorem read_odd (G : Graph V E) (f : Mask E) (x : V) (a : Config V E) :
    ConeMass.event G ∅ x a ∧ markedOdd f x (ConeMass.recoverMark G x a) ↔
      FieldParity.Empty G a ∧ rep G a x ∈ odd G a f := by
  rw [markedOdd,read_flux,mem_odd]
  have hm : x ∈ (ConeMass.recoverMark G x a).1 := (mem_block _ _ _ _).mpr rfl
  simp only [ConeMass.event,Parity,source,prod_empty,mul_one,FieldParity.Empty,
    empty_subset,hm,Roots,rep_rep,true_and,and_true,and_assoc]

theorem marked_odd_mass (G : Graph V E) (f : Mask E) (x : V) :
    ConeMass.Chart.mass G ∅ (markedOdd f x) =
      (∑ a : Config V E with FieldParity.Empty G a ∧ rep G a x ∈ odd G a f,
        mass G a) / G.Z^2 := by
  rw [ConeMass.disintegrate_at (u:=x) G _ (fun _ _ h => h.1)]
  simp only [read_odd]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.read_flux
#print axioms FieldParity.Local.Zero.read_odd
#print axioms FieldParity.Local.Zero.marked_odd_mass
