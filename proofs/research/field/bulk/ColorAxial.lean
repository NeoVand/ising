import ColorBulk
import StrictAxial
noncomputable section
open IsingCover IsingCover.Periodic IsingWind IsingWind.Flat TilePressure
open Real Finset Filter Topology
open scoped Classical
namespace FieldColor


variable {Δ : AddSubgroup Cubic}

def undo (n : ℕ) : Cubic → Cubic := Function.invFun (times Cubic (size n))

theorem undo_scale (n : ℕ) (x : Cubic) : undo n (size n • x) = x :=
  Function.leftInverse_invFun (show Function.Injective (times Cubic (size n)) from
    cubic_free _ (size_pos n)) x

def expand (c : Character Δ) (n : ℕ) : Character (family Δ n) where
  bit t := c.bit (undo n t)
  sub x hx y hy := by
    obtain ⟨a,ha,rfl⟩ := mem_family.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_family.mp hy
    rw [← smul_sub,undo_scale,undo_scale,undo_scale,c.sub _ ha _ hb]
  nonzero := by
    obtain ⟨a,ha,he⟩ := c.nonzero
    exact ⟨_,mem_family.mpr ⟨a,ha,rfl⟩,by rw [undo_scale,he]⟩

theorem expanded (c : Character Δ) (n : ℕ) :
    (expand c n).kernel = family c.kernel n := by
  ext t
  change (t ∈ family Δ n ∧ c.bit (undo n t) = false) ↔ _
  rw [mem_family,mem_family]
  constructor
  · rintro ⟨⟨a,ha,rfl⟩,he⟩
    rw [undo_scale] at he
    exact ⟨a,⟨ha,he⟩,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    rw [undo_scale]
    exact ⟨⟨a,ha.1,rfl⟩,ha.2⟩

theorem axial {n : ℕ} [NeZero n] {k h : ℝ} (hk : 0 ≤ k) (hh : h ≠ 0) (hn : 3 ≤ n) :
    Spin.cubePressure n k h - IsingShort.longPressure n k h ≤ cost |h| n / (2*n) := by
  let : Fintype (Cubic ⧸ family ⊤ n) := vertices ⊤ n
  let : Fintype (Cubic ⧸ family (TransferBridge.rect 2 1) n) := vertices _ n
  have he := expanded DiagonalStrict.firstBit n
  rw [DiagonalStrict.first_kernel] at he
  have hc : pressure (family ⊤ n) axis (fun _ => k) h = Spin.cubePressure n k h :=
    TransferBridge.cube k h hn
  have hl : pressure (family (TransferBridge.rect 2 1) n) axis (fun _ => k) h =
      IsingShort.longPressure n k h := TransferBridge.long k h hn
  rw [← hc,← hl]
  have hu := step _ he (scaled ⊤ (NeZero.pos n)) (fun _ => hk) (abs_pos.mpr hh)
  rcases hh.lt_or_gt with hs|hs
  · rw [reflect _ _ h,reflect (family (TransferBridge.rect 2 1) n) _ h]
    rw [← abs_of_neg hs]
    exact hu.2
  · rw [abs_of_pos hs] at hu ⊢
    exact hu.2

end FieldColor
#print axioms FieldColor.undo_scale
#print axioms FieldColor.expanded
#print axioms FieldColor.axial
