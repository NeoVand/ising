import GluePath
import GlueEvents
import GlueFamily
import CyclicSpectrum

/-! The geometric interface for the physical packet. No marginal,
factorization, cyclic normalization or two-ring estimate is supplied. -/
noncomputable section
namespace FieldGlue
open Finset Real IsingCover IsingCyclic IsingBand WindingBand
open scoped Classical
variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} {f : Mask E} {t : ℕ} {m e h : ℝ} {x : Offset} {p : Pole.Law}

structure Geometry (G : Graph V E) (f : Mask E) (p : Pole.Law)
    (h m : ℝ) (t : ℕ) (x : Offset) (e : ℝ) where
  I : Type
  J : Type
  A : Type
  fi : Fintype I
  fj : Fintype J
  Y : I → Batch t
  U : J → Batch t
  B : Book A p
  full : Atlas (Sum.elim Y U) B x
  D : ℝ
  a : ℝ
  ε : ℝ
  ρ : ℝ
  bad : ℝ
  small : ℝ
  he : 0 ≤ ε
  ha : 0 < a
  hD : 0 ≤ D
  fam : ∀ i, Family G f (Y i) D a ε m ρ
  inject : Function.Injective (fun z : Σ i, (fam i).R => (fam z.1).shape z.2)
  connected : ∀ i r j v, Route (((fam i).ring r).net j) (start _) v
  exception : excluded G f (fun z : Σ i, (fam i).R => (fam z.1).shape z.2) ≤ bad
  omitted : (∑ j, openBatch (U j)) ≤ small
  budget : let K := (Fintype.card V:ℝ) * (2*rate m t)
           let L := Regular.localCost D a (chosen D a) ε ρ
           bad + factor V h t * (K*(1+L)+bad) + K*(L+small) ≤ e

attribute [instance] Geometry.fi Geometry.fj
namespace Geometry

variable (H : Geometry G f p h m t x e)
def shapes (z : Σ i, (H.fam i).R) := (H.fam z.1).shape z.2

theorem unique (i : H.I) : Function.Injective (H.fam i).shape := by
  intro r s h
  have he : (⟨i,r⟩ : Σ j, (H.fam j).R) = ⟨i,s⟩ := H.inject h
  simpa using he

theorem positive (hk : ∀ i, 0 < G.K i) (i : H.I) (r : (H.fam i).R) (j) :
    0 < ((H.fam i).ring r).letter j := by
  apply openMass_pos _ (H.connected i r j)
  intro l
  let r' := (H.fam i).ring r
  change 0 < (glue r'.net).K ⟨j,l⟩
  rw [← r'.cut.KA]
  exact hk _

def batches (hk : ∀ i, 0 < G.K i) (i : H.I) :=
  (H.fam i).regular (fun j => (hk j).le) (H.unique i) H.hD H.ha (H.positive hk i)

theorem catalogue (hk : ∀ i, 0 < G.K i) :
    Catalogue (H.batches hk) H.shapes G f := by
  refine ⟨H.inject,?_⟩
  intro i r
  change ((H.fam i).ring r).weight = _
  rw [Ring.law]
  apply sum_congr rfl
  intro z _
  exact congrArg (fun t => prob G z * t) (tests_eq)

include H in
theorem packet (hk : ∀ i, 0 < G.K i) (hh : 0 < h) (hg : ∀ v, h ≤ G.h v)
    (hl : FieldColor.Local G f t) (ht : 0 < t) (hp : Pole.Positive p) (hs : SubLaw p) :
    Nonempty (Packet p m t (Fintype.card V) x (1-G.coverZ f/G.Z^2) e) := by
  let C := H.catalogue hk
  let K := (Fintype.card V:ℝ) * (2*rate m t)
  let L := Regular.localCost H.D H.a (chosen H.D H.a) H.ε H.ρ
  have hm : allMass G f ≤ K*(1+L)+H.bad :=
    C.mass (chosen_uniform _ H.ha) (mul_nonneg (by norm_num) (rate_pos _ _).le)
      H.he H.exception (hs.open_mass hp H.full)
  have hf : 0 ≤ factor V h t := by
    unfold factor
    have hu := cosh_pos (2*h)
    positivity
  obtain ⟨E⟩ := C.trim (fun j => (hk j).le) hh.le hg hl ht H.exception
    (mul_le_mul_of_nonneg_left hm hf)
  exact ⟨⟨H.I,H.J,H.A,H.fi,H.fj,H.Y,H.U,H.B,H.full,H.D,H.a,H.ε,H.ρ,
    H.bad,_,H.small,H.he,H.ha,H.batches hk,E,H.omitted,H.budget⟩⟩

end Geometry
end FieldGlue
#print axioms FieldGlue.Geometry.unique
#print axioms FieldGlue.Geometry.positive
#print axioms FieldGlue.Geometry.catalogue
#print axioms FieldGlue.Geometry.packet

