import GlueHeight
import GlueComponent
import CyclicPhysical

/-! A marked physical ring, its edge sums and its deletion charts.
The input gives one lifted height and one incremental logarithm per
letter, with the physical normalization proved below. -/
noncomputable section
namespace FieldGlue
open Finset IsingCover Real IsingBand
open scoped Classical
variable {V E : Type} {G : Graph V E} {f : Mask E}
variable {M t : ℕ} [NeZero M]

structure Ring (G : Graph V E) (f : Mask E) (t M : ℕ) [NeZero M] where
  X : Fin M → Type
  A : Fin M → Type
  fx : ∀ i, Fintype (X i)
  fa : ∀ i, Fintype (A i)
  net : Cycle X A
  cut : Split G (glue net)
  heights : Heights net (f ∘ cut.emb) t

attribute [instance] Ring.fx Ring.fa

namespace Ring
variable (r : Ring G f t M)
def site (i : Fin M) := r.cut.inside ⟨i,none⟩
def shape := r.cut.indicator
def letter (i : Fin M) := openMass (r.net i) (start _) (stop _)
def inner := 2 * ∏ i, r.letter i

theorem site_injective : Function.Injective r.site := by
  intro i j h
  have he := r.cut.vertices.injective h
  exact congrArg Sigma.fst (Sum.inl.inj he)

theorem letter_nonneg (hK : ∀ i, 0 ≤ G.K i) (i : Fin M) : 0 ≤ r.letter i := by
  apply openMass_nonneg
  intro e
  change 0 ≤ (glue r.net).K ⟨i,e⟩
  rw [← r.cut.KA]
  exact hK _

theorem inner_eq :
    oddMass (glue r.net) (f ∘ r.cut.emb) = r.inner :=
  internal_sum r.net r.heights.winding

variable [Fintype V] [Fintype E] [DecidableEq V]

def weight := r.inner * r.cut.tau^2

theorem law [DecidableEq E] :
    r.weight = ∑ z, prob G z * (if ∃ k ∈ FieldParity.Local.odd G z f,
        FieldParity.mark G z k = r.shape then 1 else 0) := by
  rw [weight,← r.inner_eq,← r.cut.marginal (⟨0,none⟩ : Node r.X)]
  apply sum_congr rfl
  intro z _
  by_cases h : FieldParity.Empty G z
  · apply congrArg (fun x => prob G z * x)
    exact if_congr (r.cut.occurs_root (⟨0,none⟩ : Node r.X) f h) rfl rfl
  · simp [prob,h]

open IsingCyclic

/-- The four charts use their own coordinate sets. Their log value at
the union agrees with the physical deletion ratio of the given ring.
The sum condition is the enumeration of the letters by four disjoint
arcs. L includes the exterior log alone before squaring. -/
structure Faces (L : Fin M → ℝ) (ε : ℝ) where
  T : Type
  F : Finset T → ℝ
  A : Finset T
  B : Finset T
  C : Finset T
  D : Finset T
  a : Arc T
  b : Arc T
  c : Arc T
  d : Arc T
  e : ℝ
  opposite : Opposite F A B C D e
  prevA : a.Local F A B e
  prevB : b.Local F B C e
  prevC : c.Local F C D e
  prevD : d.Local F D A e
  small : 2*budget a b c d e ≤ 1
  err : 4*budget a b c d e ≤ ε
  full : F (A ∪ B ∪ C ∪ D) = log r.cut.tau
  enumerate : ∑ i, L i = a.total+b.total+c.total+d.total

def factor (m : ℝ) (L : Fin M → ℝ) (i : Fin M) :=
  exp (m*r.heights.rise i) * r.letter i * exp (2*L i)

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem telescope (m : ℝ) (L : Fin M → ℝ) :
    (2*rate m t) * (∏ i, r.factor m L i) = r.inner * exp (2 * ∑ i, L i) := by
  unfold factor inner rate
  rw [prod_mul_distrib,prod_mul_distrib,← exp_sum,← exp_sum,← mul_sum,← mul_sum,
    r.heights.sum_rise]
  have h : exp (-m*t) * exp (m*t) = 1 := by rw [← exp_add,neg_mul,neg_add_cancel,exp_zero]
  linear_combination 2 * (∏ i, r.letter i) * exp (2 * ∑ i, L i) * h

theorem actual : r.weight = r.inner * exp (2*log r.cut.tau) := by
  rw [two_mul,exp_add,exp_log r.cut.tau_pos,weight,sq]

def certify (hK : ∀ i, 0 ≤ G.K i) {L : Fin M → ℝ} {ε m Y : ℝ}
    (C : r.Faces L ε) (hY : Y = (2*rate m t)*(∏ i, r.factor m L i)) :
    Charts r.weight Y ε where
  V := C.T
  f := C.F
  A := C.A
  B := C.B
  C := C.C
  D := C.D
  a := C.a
  b := C.b
  c := C.c
  d := C.d
  K := r.inner
  e := C.e
  nonneg := mul_nonneg (by norm_num) (prod_nonneg fun i _ => r.letter_nonneg hK i)
  opposite := C.opposite
  prevA := C.prevA
  prevB := C.prevB
  prevC := C.prevC
  prevD := C.prevD
  small := C.small
  error := C.err
  actual := by rw [C.full,r.actual]
  profile := by rw [hY,r.telescope,C.enumerate]

end Ring
end FieldGlue
#print axioms FieldGlue.Ring.site_injective
#print axioms FieldGlue.Ring.letter_nonneg
#print axioms FieldGlue.Ring.inner_eq
#print axioms FieldGlue.Ring.law
#print axioms FieldGlue.Ring.telescope
#print axioms FieldGlue.Ring.actual
#print axioms FieldGlue.Ring.certify

