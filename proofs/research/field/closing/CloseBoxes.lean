import CloseBoundary
import GlueBoxes

/-! The relative estimate for physical letters, then its use at both
depths and both rectangular volumes. -/
noncomputable section
namespace FieldGlue
open Finset Real IsingCover IsingBand IsingCyclic WindingBand
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [dV : DecidableEq V] [DecidableEq E]
variable {G : Graph V E} {f : Mask E} {t M : ℕ} {κ m ε e h : ℝ} {x : Offset} {p : Pole.Law}

theorem Ring.PhysicalBoundary.letters [NeZero M] {r : Ring G f t M}
    (H : r.PhysicalBoundary κ h ε) (hk : 0 ≤ κ) (hp : 0 ≤ h)
    (hg : ∀ i, 0 < G.K i) (hh : ∀ v, G.h v = h) (m : ℝ) :
    |exp (m*t) * r.cut.tau^2 * (∏ i, r.letter i) - ∏ i, r.factor m H.logStep i| ≤
      ε * ∏ i, r.factor m H.logStep i := by
  let K := exp (m*t) * ∏ i, r.letter i
  have hK : 0 ≤ K := mul_nonneg (exp_pos _).le
    (prod_nonneg fun i _ => r.letter_nonneg (fun j => (hg j).le) i)
  have he : ∏ i, r.factor m H.logStep i = K * ∏ i, exp (2*H.logStep i) := by
    unfold K Ring.factor
    rw [prod_mul_distrib,prod_mul_distrib,← exp_sum,← mul_sum,r.heights.sum_rise]
  rw [he,mul_right_comm (exp (m*t)) (r.cut.tau^2)]
  change |K * _ - K * _| ≤ _
  rw [← mul_sub,abs_mul,abs_of_nonneg hK,mul_left_comm ε K]
  apply mul_le_mul_of_nonneg_left _ hK
  rw [show dV = fun u v => Classical.propDecidable (u = v) from Subsingleton.elim _ _]
  exact H.relative hk hp hg hh

namespace Close

structure Data (G : Graph V E) (f : Mask E) (p : Pole.Law)
    (κ h m : ℝ) (t : ℕ) (x : Offset) (e : ℝ) where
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
  fam : ∀ i, Readings G f (Y i) κ h D a ε m ρ
  inject : Function.Injective (fun z : Σ i, (fam i).R => ((fam z.1).ring z.2).shape)
  connected : ∀ i r j v, Route (((fam i).ring r).net j) (start _) v
  exception : excluded G f (fun z : Σ i, (fam i).R => ((fam z.1).ring z.2).shape) ≤ bad
  omitted : (∑ j, openBatch (U j)) ≤ small
  budget : let K := (Fintype.card V:ℝ) * (2*rate m t)
           let L := Regular.localCost D a (chosen D a) ε ρ
           bad + factor V h t * (K*(1+L)+bad) + K*(L+small) ≤ e

def Data.geometry (H : Data G f p κ h m t x e) (hk : 0 ≤ κ) (hp : 0 ≤ h)
    (hg : ∀ i, 0 < G.K i) (hh : ∀ v, G.h v = h) :
    Geometry G f p h m t x e where
  I := H.I
  J := H.J
  A := H.A
  fi := H.fi
  fj := H.fj
  Y := H.Y
  U := H.U
  B := H.B
  full := H.full
  D := H.D
  a := H.a
  ε := H.ε
  ρ := H.ρ
  bad := H.bad
  small := H.small
  he := H.he
  ha := H.ha
  hD := H.hD
  fam i := (H.fam i).family hk hp hg hh
  inject := H.inject
  connected := H.connected
  exception := H.exception
  omitted := H.omitted
  budget := H.budget

variable {δ C : ℝ} {k n r s : ℕ} [NeZero n] [NeZero t] [NeZero r] [NeZero s]

def Presented (κ h m : ℝ) (p : Pole.Law) (t : ℕ) [NeZero t] (w : Box.Plane r s)
    (x : Offset) (e : ℝ) : Prop :=
  Nonempty (Data (Box.lattice t w κ h) (Box.cut t r s) p κ h m t x e)

theorem Presented.geometry {w : Box.Plane r s} (H : Presented κ h m p t w x e)
    (hk : 0 < κ) (hp : 0 ≤ h) : HasGeometry κ h m p t w x e := by
  obtain ⟨U⟩ := H
  exact ⟨U.geometry hk.le hp (fun _ => hk) (fun _ => rfl)⟩

structure Boxes (κ h m δ C : ℝ) (k : ℕ) (p : Pole.Law) (n : ℕ) [NeZero n] : Prop where
  single : ∀ w : Mom n, Presented κ h m p n w (representative w) (Pole.error m δ C k n n)
  long : ∀ w : Mom n, Presented κ h m p (2*n) w (representative w) (Pole.error m δ C k n (2*n))
  first : Presented κ h m p n (0:Box.Plane n (2*n)) (representative (0:Mom n))
    (Pole.error m δ C k n n)
  second : Presented κ h m p n (0:Box.Plane (2*n) (2*n)) (representative (0:Mom n))
    (Pole.error m δ C k n n)

theorem Boxes.geometry (H : Boxes κ h m δ C k p n) (hk : 0 < κ) (hp : 0 ≤ h) :
    FieldGlue.Boxes κ h m δ C k p n :=
  ⟨fun w => (H.single w).geometry hk hp,fun w => (H.long w).geometry hk hp,
    H.first.geometry hk hp,H.second.geometry hk hp⟩

theorem Boxes.cuts (H : Boxes κ h m δ C k p n) (hk : 0 < κ) (hh : 0 < h)
    (hn : 3 ≤ n) (hp : Pole.Positive p) (hs : SubLaw p) :
    Pole.Cuts κ h m δ C k p n :=
  ((H.geometry hk hh.le).cyclic hk hh hn hp hs).cuts hp hs

end Close
end FieldGlue
#print axioms FieldGlue.Ring.PhysicalBoundary.letters
#print axioms FieldGlue.Close.Data.geometry
#print axioms FieldGlue.Close.Presented.geometry
#print axioms FieldGlue.Close.Boxes.geometry
#print axioms FieldGlue.Close.Boxes.cuts

