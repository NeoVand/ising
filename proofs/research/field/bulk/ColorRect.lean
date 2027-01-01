import ColorAxial
noncomputable section
open IsingCover IsingCover.Periodic IsingWind IsingWind.Flat TilePressure
open Real Finset Filter Topology
open scoped Classical
namespace FieldColor

open TransferBridge (rect rect_period)
variable {m n : ℕ} [NeZero m] [NeZero n]

def axialMap : Cubic →+ Cubic where
  toFun w := ![w 0,0,0]
  map_zero' := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> simp

theorem projection {x : Cubic} (hx : x ∈ rect m n) : axialMap x ∈ family ⊤ m := by
  rw [TransferBridge.cube_period (NeZero.pos m)]
  exact ⟨((rect_period m n x).mp hx).1,dvd_zero _,dvd_zero _⟩

def along (m n : ℕ) [NeZero m] [NeZero n] : Character (rect m n) where
  bit x := (expand DiagonalStrict.firstBit m).bit (axialMap x)
  sub x hx y hy := by rw [map_sub,Character.sub _ _ (projection hx) _ (projection hy)]
  nonzero := by
    have hd : m • axis 0 ∈ rect m n := by
      rw [rect_period]
      simp [axis,Pi.smul_apply]
    refine ⟨_,hd,?_⟩
    rw [map_nsmul]
    change DiagonalStrict.firstBit.bit (undo m (m • axialMap (axis 0))) = true
    have he := undo_scale m (axialMap (axis 0))
    rw [size_eq (NeZero.pos m)] at he
    rw [he]
    decide

theorem along_kernel : (along m n).kernel = rect (2*m) n := by
  ext x
  change (x ∈ rect m n ∧ (expand DiagonalStrict.firstBit m).bit (axialMap x) = false) ↔ _
  have he := expanded DiagonalStrict.firstBit m
  rw [DiagonalStrict.first_kernel] at he
  have hx : (axialMap x ∈ (expand DiagonalStrict.firstBit m).kernel) ↔ (↑(2*m : ℕ):ℤ) ∣ x 0 := by
    rw [he,TransferBridge.scaled (rect_period 2 1) (NeZero.pos m)]
    exact ⟨fun h => h.1,fun h => ⟨h,dvd_zero _,dvd_zero _⟩⟩
  constructor
  · rintro ⟨ha,hb⟩
    exact (rect_period _ _ x).mpr ⟨hx.mp ⟨projection ha,hb⟩,((rect_period _ _ x).mp ha).2⟩
  · intro h
    obtain ⟨ha,hb⟩ := (rect_period _ _ x).mp h
    have hd : (m:ℤ) ∣ (↑(2*m:ℕ):ℤ) := by rw [Nat.cast_mul]; exact dvd_mul_left _ _
    exact ⟨(rect_period _ _ x).mpr ⟨dvd_trans hd ha,hb⟩,(hx.mpr ha).2⟩

end FieldColor
#print axioms FieldColor.projection
#print axioms FieldColor.along_kernel
