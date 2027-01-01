import GlueRect

/-! From the same microscopic hypotheses on each of four physical
tori to the square and rectangular hypotheses of CyclicSpectrum. -/
noncomputable section
namespace FieldGlue
open IsingCover IsingCyclic IsingBand WindingBand
variable {κ h m δ C : ℝ} {k n t r s : ℕ} [NeZero n] [NeZero t] [NeZero r] [NeZero s]
variable {p : Pole.Law}

def HasGeometry (κ h m : ℝ) (p : Pole.Law) (t : ℕ) [NeZero t] (w : Box.Plane r s)
    (x : Offset) (e : ℝ) : Prop :=
  Nonempty (Geometry (Box.lattice t w κ h) (Box.cut t r s) p h m t x e)

theorem HasGeometry.packet {w : Box.Plane r s} {x : Offset} {e : ℝ}
    (H : HasGeometry κ h m p t w x e)
    (hκ : 0 < κ) (hh : 0 < h) (hp : Pole.Positive p) (hs : SubLaw p) :
    Nonempty (Packet p m t (t*r*s) x (1-(Box.lattice t w κ h).coverZ
      (Box.cut t r s)/(Box.lattice t w κ h).Z^2) e) := by
  obtain ⟨u⟩ := H
  rw [← Box.card]
  exact u.packet (fun _ => hκ) hh (fun _ => le_rfl) (Box.small w κ h) (NeZero.pos t) hp hs

structure Boxes (κ h m δ C : ℝ) (k : ℕ) (p : Pole.Law) (n : ℕ) [NeZero n] : Prop where
  single : ∀ w : Mom n, HasGeometry κ h m p n w (representative w) (Pole.error m δ C k n n)
  long : ∀ w : Mom n, HasGeometry κ h m p (2*n) w (representative w) (Pole.error m δ C k n (2*n))
  first : HasGeometry κ h m p n (0:Box.Plane n (2*n)) (representative (0:Mom n))
    (Pole.error m δ C k n n)
  second : HasGeometry κ h m p n (0:Box.Plane (2*n) (2*n)) (representative (0:Mom n))
    (Pole.error m δ C k n n)

theorem Boxes.cyclic (H : Boxes κ h m δ C k p n) (hκ : 0 < κ) (hh : 0 < h) (hn : 3 ≤ n)
    (hp : Pole.Positive p) (hs : SubLaw p) : IsingCyclic.Boxes κ h m δ C k p n := by
  constructor
  · intro w
    have u := (H.single w).packet hκ hh hp hs
    rw [Box.square_deficit hn,show n*n*n=n^2*n by ring] at u
    exact u
  · intro w
    have u := (H.long w).packet hκ hh hp hs
    rw [Box.square_deficit hn,show 2*n*n*n=n^2*(2*n) by ring] at u
    exact u
  · have u := H.first.packet hκ hh hp hs
    rw [Box.first hn,show n*n*(2*n)=2*n^3 by ring] at u
    exact u
  · have u := H.second.packet hκ hh hp hs
    rw [Box.second hn,show n*(2*n)*(2*n)=4*n^3 by ring] at u
    exact u

end FieldGlue
#print axioms FieldGlue.HasGeometry.packet
#print axioms FieldGlue.Boxes.cyclic

