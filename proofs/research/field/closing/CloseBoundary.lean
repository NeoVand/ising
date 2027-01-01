import CloseCompare
import CloseLift
import CloseProfile
import GlueFaces
import GlueFamily

/-! Local volumes for adjacent arcs, mapped back to bulk sites. All
four errors arise from separation and counts of bonds. The history
beyond a common lift is represented by the remote bulk sites. -/
noncomputable section
namespace FieldGlue.Close
open Finset Real IsingCover FieldParity.Local IsingWind.Flat IsingCyclic
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} {κ h : ℝ} {D Λ : Finset Cubic} {δ : ℝ} {A B : Finset V}

namespace Chart

structure Interior (H : Chart G κ Λ) (h : ℝ) (A : Finset V) (δ : ℝ) where
  placed : H.Placed A
  d : ℕ
  buffer : Buffer (A.image H.pull) Λ d
  shell : shellCost h (A.image H.pull) Λ d ≤ δ
  bonds : torusCost G h H.e (A.image H.pull) d ≤ δ

theorem Interior.compare {H : Chart G κ Λ} (U : H.Interior h A δ)
    (hk : 0 ≤ κ) (hp : 0 ≤ h) (hg : ∀ i, 0 ≤ G.K i) (hh : ∀ v, G.h v = h) :
    |pot G A - F κ h (A.image H.pull)| ≤ δ := by
  have ht := compare_window H.patch U.buffer hk hp hg hh (H.push_height U.buffer)
    (H.push_out _) (fun u hu => by rw [push_image]; exact U.buffer.high _ hu)
  rw [H.back U.placed] at ht
  exact ht.trans (max_le U.shell U.bonds)

end Chart

structure ArcData (G : Graph V E) (κ h : ℝ) (A B : Finset V) (δ : ℝ) where
  Λ : Finset Cubic
  H : Chart G κ Λ
  prev : H.Interior h A δ
  both : H.Interior h (A ∪ B) δ
  z : V
  start_placed : z ∈ Set.range H.e
  joint : Far h {H.pull z} (B.image H.pull) δ
  n : ℕ
  sets : ℕ → Finset V
  piece : ℕ → Finset V
  past : ℕ → Finset Cubic
  first : sets 0 = A ∪ {z}
  last : sets n = A ∪ {z} ∪ B
  update : ∀ i < n, sets (i+1) = sets i ∪ piece i
  memory : ∀ i < n, Far h (past i) ((piece i).image H.pull) δ

namespace ArcData
variable (T : ArcData G κ h A B δ)

def history (i : ℕ) := (T.sets i).image T.H.pull ∪ T.past i
def addition (i : ℕ) := (T.piece i).image T.H.pull
def L (i : ℕ) := F κ h (T.history i ∪ T.addition i) - F κ h (T.history i)

def arc : Arc V where
  F S := F κ h (S.image T.H.pull)
  z := T.z
  n := T.n
  sets := T.sets
  L := T.L

theorem local_data (hk : 0 ≤ κ) (hp : 0 ≤ h) (hg : ∀ i, 0 ≤ G.K i)
    (hh : ∀ v, G.h v = h) : T.arc.Local (pot G) A B δ := by
  refine ⟨T.prev.compare hk hp hg hh,T.both.compare hk hp hg hh,?_,T.first,T.last,?_⟩
  · simp only [arc,IsingCyclic.mixed,image_union,image_singleton]
    exact T.joint.bound hk hp (A.image T.H.pull)
  · intro i hi
    change |T.L i - (F κ h ((T.sets (i+1)).image T.H.pull) -
      F κ h ((T.sets i).image T.H.pull))| ≤ _
    rw [T.update i hi,image_union]
    exact (T.memory i hi).extra hk hp ((T.sets i).image T.H.pull)

end ArcData
end FieldGlue.Close
#print axioms FieldGlue.Close.Chart.Interior.compare
#print axioms FieldGlue.Close.ArcData.local_data
end

/-! Absolute normalization for a ring with four local physical charts.
The input concerns lifts, vertex lists and scalar distance bounds. -/
noncomputable section
namespace FieldGlue.Ring
open IsingCover FieldParity.Local IsingWind.Flat IsingCyclic Finset Real
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
variable {G : Graph V E} {t M : ℕ} [NeZero M] {f : Mask E} {κ h ε : ℝ}

structure PhysicalBoundary (r : Ring G f t M) (κ h ε : ℝ) where
  A : Finset V
  B : Finset V
  C : Finset V
  D : Finset V
  cover : A ∪ B ∪ C ∪ D = r.cut.region
  d : ℕ
  ac : Apart G C A (d+2)
  bd : Apart G D B (d+2)
  e : ℝ
  decay : (Fintype.card E:ℝ)^2 * cost h d ≤ e
  ab : Close.ArcData G κ h A B e
  bc : Close.ArcData G κ h B C e
  cd : Close.ArcData G κ h C D e
  da : Close.ArcData G κ h D A e
  order : Fin M ≃ Slots ab.arc bc.arc cd.arc da.arc
  small : 2*budget ab.arc bc.arc cd.arc da.arc e ≤ 1
  err : 4*budget ab.arc bc.arc cd.arc da.arc e ≤ ε

namespace PhysicalBoundary
variable {r : Ring G f t M} (H : r.PhysicalBoundary κ h ε)

def logStep (i : Fin M) :=
  logs H.ab.arc H.bc.arc H.cd.arc H.da.arc (H.order i)

def certify (hk : 0 ≤ κ) (hp : 0 ≤ h) (hg : ∀ i, 0 ≤ G.K i) (hh : ∀ v, G.h v = h) :
    r.Boundary H.logStep h ε where
  A := H.A
  B := H.B
  C := H.C
  D := H.D
  cover := H.cover
  a := H.ab.arc
  b := H.bc.arc
  c := H.cd.arc
  d := H.da.arc
  order := H.order
  read _ := rfl
  dist := H.d
  ac := H.ac
  bd := H.bd
  e := H.e
  decay := H.decay
  prevA := H.ab.local_data hk hp hg hh
  prevB := H.bc.local_data hk hp hg hh
  prevC := H.cd.local_data hk hp hg hh
  prevD := H.da.local_data hk hp hg hh
  small := H.small
  err := H.err

def faces (hk : 0 ≤ κ) (hp : 0 ≤ h) (hg : ∀ i, 0 < G.K i) (hh : ∀ v, G.h v = h) :
    r.Faces H.logStep ε :=
  (H.certify hk hp (fun i => (hg i).le) hh).faces hg hp (fun v => (hh v).ge)

theorem relative (hk : 0 ≤ κ) (hp : 0 ≤ h) (hg : ∀ i, 0 < G.K i) (hh : ∀ v, G.h v = h) :
    |r.cut.tau^2 - ∏ i, exp (2*H.logStep i)| ≤ ε * ∏ i, exp (2*H.logStep i) := by
  let Q := H.faces hk hp hg hh
  have hu := relative_exp
    (compare_logs Q.opposite Q.prevA Q.prevB Q.prevC Q.prevD) Q.small
  have hl : r.cut.tau^2 = exp (2*log r.cut.tau) := by
    rw [two_mul,exp_add,exp_log r.cut.tau_pos,sq]
  rw [hl,← exp_sum,← mul_sum,← Q.full,Q.enumerate]
  exact hu.trans (mul_le_mul_of_nonneg_right Q.err (exp_pos _).le)

end PhysicalBoundary
end FieldGlue.Ring
#print axioms FieldGlue.Ring.PhysicalBoundary.certify
#print axioms FieldGlue.Ring.PhysicalBoundary.faces
#print axioms FieldGlue.Ring.PhysicalBoundary.relative
end

/-! Constructor at the exact input to the physical packet. It uses
per-letter single-step weights and a local comparison for the short
suffix. For longer suffixes it suffices to bound pair costs. -/
noncomputable section
namespace FieldGlue.Close
open Finset Real IsingCover FieldParity.Local IsingWind.Flat IsingCyclic
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [dV : DecidableEq V] [DecidableEq E]
variable {G : Graph V E} {f : Mask E} {κ h D a ε m ρ : ℝ} {t : ℕ} {g : Batch t}

inductive SuffixStep (κ h δ full short : ℝ) (j : ℕ) : Prop
  | tiny (early : j ≤ 1) (ht : 2 * (full-short) ≤ δ)
  | distant (S A B : Finset Cubic) (gap : Far h A B (δ/2))
      (hf : full = F κ h (S ∪ A ∪ B) - F κ h (S ∪ A))
      (hs : short = F κ h (S ∪ B) - F κ h S)
  | profiled (S A B : Finset Cubic) (gap : ProfileGap h A B (δ/2))
      (hf : full = F κ h (S ∪ A ∪ B) - F κ h (S ∪ A))
      (hs : short = F κ h (S ∪ B) - F κ h S)

theorem SuffixStep.bound {δ full short : ℝ} {j : ℕ} (H : SuffixStep κ h δ full short j)
    (hk : 0 ≤ κ) (hp : 0 ≤ h) : 2 * (full-short) ≤ δ := by
  cases H with
  | tiny _ ht => exact ht
  | distant S A B gap hf hs =>
    rw [hf,hs]
    linarith only [(abs_le.mp (gap.extra hk hp S)).2]
  | profiled S A B gap hf hs =>
    rw [hf,hs]
    exact gap.step hk hp S

structure Readings (G : Graph V E) (f : Mask E) (g : Batch t) (κ h D a ε m ρ : ℝ) where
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
  chart : ∀ r, (ring r).PhysicalBoundary κ h ε
  logs : R → ℕ → Fin g.M → ℝ
  read : ∀ r, logs r g.M = (chart r).logStep
  profile : ∀ r k i (j : ℕ), 0 < j → j ≤ g.M →
    g.P (word r k) i j = (ring r).factor m (logs r j) (k+i)
  tails : ∀ r i (j : Fin g.M),
    SuffixStep κ h (D*exp (-(2*a*j.val))) (logs r g.M i) (logs r (j.val+1) i) j.val
  many : ρ ≤ (g.M:ℝ)

def Readings.family (Q : Readings G f g κ h D a ε m ρ) (hk : 0 ≤ κ) (hp : 0 ≤ h)
    (hg : ∀ i, 0 < G.K i) (hh : ∀ v, G.h v = h) :
    Family G f g D a ε m ρ where
  origin := Q.origin
  R := Q.R
  fin := Q.fin
  ring := Q.ring
  word := Q.word
  recover := Q.recover
  readback := Q.readback
  place := Q.place
  rotate := Q.rotate
  rotate_word := Q.rotate_word
  L := Q.logs
  chart r := by
    rw [Q.read,show dV = fun a b => Classical.propDecidable (a = b) from Subsingleton.elim _ _]
    exact (Q.chart r).faces hk hp hg hh
  ps := Q.profile
  memory r i j := (Q.tails r i j).bound hk hp
  many := Q.many

end FieldGlue.Close
#print axioms FieldGlue.Close.SuffixStep.bound
#print axioms FieldGlue.Close.Readings.family
end

