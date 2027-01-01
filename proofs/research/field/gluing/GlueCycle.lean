import GlueNetwork
import Mathlib.Algebra.Ring.Fin

/-! Each piece has two distinguished endpoints and arbitrary interior
vertices. The right endpoint of i becomes the left endpoint of i+1.
Each bond retains its original piece label. -/
noncomputable section
namespace FieldGlue
open Finset FieldParity
open scoped Classical

variable {M : ℕ} [NeZero M] {X E : Fin M → Type}
abbrev Piece (X : Type) := Option (Option X)
abbrev Node (X : Fin M → Type) := Σ i, Option (X i)
abbrev ArcE (E : Fin M → Type) := Σ i, E i
abbrev Cycle (X E : Fin M → Type) := ∀ i, Net (Piece (X i)) (E i)
abbrev start (X : Type) : Piece X := some none
abbrev stop (X : Type) : Piece X := none

def point (i : Fin M) : Piece (X i) → Node X
  | none => ⟨i+1, none⟩
  | some u => ⟨i,u⟩

def exit (X : Type) : Piece X → Bool
  | none => true
  | some _ => false

def glue (G : Cycle X E) : Net (Node X) (ArcE E) where
  src e := point e.1 ((G e.1).src e.2)
  dst e := point e.1 ((G e.1).dst e.2)
  K e := (G e.1).K e.2

def charges (a : Charge (ArcE E)) (i : Fin M) : Charge (E i) :=
  fun e => a ⟨i,e⟩

def assemble (x : ∀ i, Piece (X i) → Bool) : Node X → Bool :=
  fun z => x z.1 (some z.2)

theorem aligned (x : ∀ i, Piece (X i) → Bool)
    (hx : ∀ i, x i none = x (i+1) (some none)) (i : Fin M) :
    assemble x ∘ point i = x i := by
  funext v
  cases v with
  | none => exact (hx i).symm
  | some _ => rfl

theorem around {B : Type} (x : Fin M → B) (h : ∀ i, x i = x (i+1)) (i j : Fin M) :
    x i = x j := by
  have ha : ∀ k : ℕ, ∀ hk : k < M, x 0 = x ⟨k,hk⟩ := by
    intro k
    induction k with
    | zero => intro _;rfl
    | succ k ih =>
      intro hk
      let v : Fin M := ⟨k,by omega⟩
      have hv : v + 1 = ⟨k+1,hk⟩ := by
        apply Fin.ext
        change (k + 1 % M) % M = k+1
        rw [Nat.mod_eq_of_lt (by omega : 1 < M)]
        exact Nat.mod_eq_of_lt hk
      exact (ih v.isLt).trans ((h v).trans (congrArg x hv))
  exact (ha _ i.isLt).symm.trans (ha _ j.isLt)

variable (G : Cycle X E) (a : Charge (ArcE E))

theorem stays_glue (x : Node X → Bool) :
    stays (glue G) a x ↔ ∀ i, stays (G i) (charges a i) (x ∘ point i) := by
  constructor
  · exact fun h i e he => h ⟨i,e⟩ he
  · exact fun h e he => h e.1 e.2 he

theorem connects_glue (h : ∀ i, connects (G i) (charges a i)) :
    connects (glue G) a := by
  intro x hx
  have hp i := h i _ ((stays_glue G a x).mp hx i)
  have hj := around (fun i => x ⟨i,none⟩) (fun i => hp i (some none) none)
  rintro ⟨i,u⟩ ⟨j,v⟩
  exact (hp i (some u) (some none)).trans ((hj i j).trans (hp j (some none) (some v)))

variable [∀ i, Fintype (E i)]

theorem bd_glue (x : Node X → Bool) :
    bd (glue G) a x = ∏ i, bd (G i) (charges a i) (x ∘ point i) := by
  unfold bd sign
  rw [Fintype.prod_sigma]
  rfl

theorem bd_aligned (x : ∀ i, Piece (X i) → Bool)
    (hx : ∀ i, x i none = x (i+1) (some none)) :
    bd (glue G) a (assemble x) = ∏ i, bd (G i) (charges a i) (x i) := by
  rw [bd_glue]
  exact prod_congr rfl fun i _ => by rw [aligned x hx]

theorem even_glue (h : ∀ i, pair (G i) (charges a i) (start _) (stop _)) :
    sourceless (glue G) a := by
  intro x
  rw [bd_glue]
  have he i : bd (G i) (charges a i) (x ∘ point i) = ε (x ⟨i,none⟩) * ε (x ⟨i+1,none⟩) := by
    rw [h i,ε_xor]; rfl
  simp_rw [he]
  rw [prod_mul_distrib, Fintype.prod_equiv (Equiv.addRight (1 : Fin M))
    (fun i => ε (x ⟨i+1,none⟩)) (fun i => ε (x ⟨i,none⟩)) (fun _ => rfl),
    ← prod_mul_distrib]
  exact prod_eq_one (fun i _ => by rw [← ε_xor];simp [ε])

end FieldGlue
#print axioms FieldGlue.aligned
#print axioms FieldGlue.around
#print axioms FieldGlue.stays_glue
#print axioms FieldGlue.connects_glue
#print axioms FieldGlue.bd_glue
#print axioms FieldGlue.bd_aligned
#print axioms FieldGlue.even_glue

