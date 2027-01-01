import GlueExterior
import GlueFar

/-! Sufficient geometric criteria for the torus side of a four-arc
comparison. Only local bulk chart comparisons remain in the data. -/
noncomputable section
namespace FieldGlue.Ring
open Finset IsingCover FieldParity.Local Real IsingCyclic
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
variable {G : Graph V E} {t M : ℕ} [NeZero M] {f : Mask E}

abbrev Slots (a b c d : Arc V) := Fin a.n ⊕ Fin b.n ⊕ Fin c.n ⊕ Fin d.n

def logs (a b c d : Arc V) : Slots a b c d → ℝ :=
  Sum.elim (fun i => a.L i) (Sum.elim (fun i => b.L i) (Sum.elim (fun i => c.L i) (fun i => d.L i)))

omit [Fintype V] [NeZero M] in
theorem read_arcs {L : Fin M → ℝ} {a b c d : Arc V}
    (order : Fin M ≃ Slots a b c d) (read : ∀ i, L i = logs a b c d (order i)) :
    ∑ i, L i = a.total+b.total+c.total+d.total := by
  rw [Fintype.sum_equiv order L (logs a b c d) read]
  simp only [Slots,logs,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Arc.total,
    ← Fin.sum_univ_eq_sum_range,add_assoc]

structure Boundary (r : Ring G f t M) (L : Fin M → ℝ) (h ε : ℝ) where
  A : Finset V
  B : Finset V
  C : Finset V
  D : Finset V
  cover : A ∪ B ∪ C ∪ D = r.cut.region
  a : Arc V
  b : Arc V
  c : Arc V
  d : Arc V
  order : Fin M ≃ Slots a b c d
  read : ∀ i, L i = logs a b c d (order i)
  dist : ℕ
  ac : Apart G C A (dist+2)
  bd : Apart G D B (dist+2)
  e : ℝ
  decay : (Fintype.card E:ℝ)^2 * cost h dist ≤ e
  prevA : a.Local (pot G) A B e
  prevB : b.Local (pot G) B C e
  prevC : c.Local (pot G) C D e
  prevD : d.Local (pot G) D A e
  small : 2*budget a b c d e ≤ 1
  err : 4*budget a b c d e ≤ ε

def Boundary.faces {r : Ring G f t M} {L : Fin M → ℝ} {h ε : ℝ} (H : r.Boundary L h ε)
    (hk : ∀ i, 0 < G.K i) (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v) :
    r.Faces L ε where
  T := V
  F := pot G
  A := H.A
  B := H.B
  C := H.C
  D := H.D
  a := H.a
  b := H.b
  c := H.c
  d := H.d
  e := H.e
  opposite := FieldGlue.opposite hk hp hh H.ac H.bd H.decay
  prevA := H.prevA
  prevB := H.prevB
  prevC := H.prevC
  prevD := H.prevD
  small := H.small
  err := H.err
  full := by rw [H.cover,r.cut.pot_region]
  enumerate := read_arcs H.order H.read

end FieldGlue.Ring
#print axioms FieldGlue.Ring.read_arcs
#print axioms FieldGlue.Ring.Boundary.faces

