import GlueRing
import CyclicRegular
/-! From physical placements and suffix data to a regular family.
The distinguished site is an actual singleton junction, and rotation
equivariance is derived from reading the same local increments. -/
noncomputable section
namespace FieldGlue
open Finset IsingCover Real IsingBand IsingCyclic
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
variable {G : Graph V E} {f : Mask E} {t : ℕ} {g : Batch t} {D a ε m ρ : ℝ}

structure Family (G : Graph V E) (f : Mask E) (g : Batch t) (D a ε m ρ : ℝ) where
  origin : V
  R : Type
  fin : Fintype R
  ring : R → Ring G f t g.M
  word : R → Fin g.M → g.X
  recover : V → g.X → V → Bool
  readback : ∀ r k, recover ((ring r).site k) (word r k) = (ring r).shape
  place : ∀ v x, ∃ r k, (ring r).site k = v ∧ word r k = x
  rotate : Fin g.M → g.X → g.X
  rotate_word : ∀ i r k, rotate i (word r k) = word r (k+i)
  L : R → ℕ → Fin g.M → ℝ
  chart : ∀ r, (ring r).Faces (L r g.M) ε
  ps : ∀ r k i (j : ℕ), 0 < j → j ≤ g.M →
    g.P (word r k) i j = (ring r).factor m (L r j) (k+i)
  memory : ∀ r i (j : Fin g.M),
    2*(L r g.M i - L r (j.val+1) i) ≤ D*exp (-(2*a*j.val))
  many : ρ ≤ (g.M:ℝ)

attribute [instance] Family.fin

namespace Family
variable (H : Family G f g D a ε m ρ)

def shape (r : H.R) := (H.ring r).shape

def index (z : H.R × Fin g.M) := ((H.ring z.1).site z.2, H.word z.1 z.2)

theorem unique (hinj : Function.Injective H.shape) : Function.Injective H.index := by
  rintro ⟨r,i⟩ ⟨s,j⟩ he
  have hr : r = s :=
    hinj ((H.readback r i).symm.trans ((congrArg (Function.uncurry H.recover) he).trans
      (H.readback s j)))
  subst s
  exact Prod.ext rfl ((H.ring r).site_injective (congrArg Prod.fst he))

theorem onto : Function.Surjective H.index := by
  rintro ⟨v,x⟩
  obtain ⟨r,k,hv,hx⟩ := H.place v x
  exact ⟨⟨r,k⟩,Prod.ext hv hx⟩

def marks (hinj : Function.Injective H.shape) :
    (H.R × Fin g.M) ≃ (Fin (Fintype.card V) × g.X) :=
  (Equiv.ofBijective _ ⟨H.unique hinj,H.onto⟩).trans
    ((Fintype.equivFin V).prodCongr (Equiv.refl _))

theorem any (x : g.X) : ∃ r k, H.word r k = x := by
  let v := H.origin
  obtain ⟨r,k,_,hx⟩ := H.place v x
  exact ⟨r,k,hx⟩

theorem rot_cancel (i : Fin g.M) (x : g.X) : H.rotate (-i) (H.rotate i x) = x := by
  obtain ⟨r,k,rfl⟩ := H.any x
  rw [H.rotate_word,H.rotate_word,add_neg_cancel_right]

include H in
def rotation : Rotation g.P where
  map i :=
    { toFun := H.rotate i
      invFun := H.rotate (-i)
      left_inv := H.rot_cancel i
      right_inv := fun x => by simpa using H.rot_cancel (-i) x }
  agrees i x j k hk := by
    obtain ⟨r,v,rfl⟩ := H.any x
    change g.P (H.rotate i (H.word r v)) j k = _
    by_cases hz : k = 0
    · rw [hz,g.valid.1,g.valid.1]
    · rw [H.rotate_word,H.ps _ _ _ k (by omega) hk,H.ps _ _ _ k (by omega) hk,add_assoc]

theorem suffix (hD : 0 ≤ D) (ha : 0 < a)
    (hw : ∀ r i, 0 < (H.ring r).letter i) :
    Suffix g.P D a := by
  refine ⟨g.valid,?_,hD,ha,?_⟩
  · intro x i
    obtain ⟨r,k,rfl⟩ := H.any x
    rw [H.ps _ _ _ _ (NeZero.pos _) le_rfl,Ring.factor]
    exact mul_pos (mul_pos (exp_pos _) (hw _ _)) (exp_pos _)
  · intro x i j
    obtain ⟨r,k,rfl⟩ := H.any x
    rw [H.ps _ _ _ _ (NeZero.pos _) le_rfl,H.ps _ _ _ _ (by omega) (by omega),
      Ring.factor,Ring.factor,mul_left_comm _ (_ * (H.ring r).letter _),← exp_add]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (exp_pos _).le (hw _ _).le)
    exact exp_le_exp.mpr (by linarith only [H.memory r (k+i) j])

theorem product (r : H.R) (k : Fin g.M) :
    whole g.P (H.word r k) = ∏ i, (H.ring r).factor m (H.L r g.M) i :=
  Fintype.prod_equiv (Equiv.addLeft k) _ _ (fun i => H.ps r k i _ (NeZero.pos _) le_rfl)

def regular (hK : ∀ i, 0 ≤ G.K i) (hinj : Function.Injective H.shape)
    (hD : 0 ≤ D) (ha : 0 < a) (hw : ∀ r i, 0 < (H.ring r).letter i) :
    Regular g (Fintype.card V) D a ε (2*rate m t) ρ where
  R := H.R
  fin := H.fin
  W r := (H.ring r).weight
  suffix := H.suffix hD ha hw
  rotations := H.rotation
  marks := H.marks hinj
  chart z := (H.ring z.1).certify hK (H.chart z.1) (m := m)
    (congrArg (fun x => (2*rate m t)*x) (H.product z.1 z.2))
  many := H.many

end Family
end FieldGlue
#print axioms FieldGlue.Family.unique
#print axioms FieldGlue.Family.onto
#print axioms FieldGlue.Family.any
#print axioms FieldGlue.Family.rot_cancel
#print axioms FieldGlue.Family.rotation
#print axioms FieldGlue.Family.suffix
#print axioms FieldGlue.Family.product
#print axioms FieldGlue.Family.regular

