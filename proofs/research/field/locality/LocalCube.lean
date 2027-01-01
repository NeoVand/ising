import LocalWindow
import LocalCubic
import Mathlib.Data.Pi.Interval
noncomputable section
namespace FieldParity.Local
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open WindingBand SpinOverlap
open scoped Classical

def cube (r : ℕ) : Finset Cubic := Icc (fun _ => -(r:ℤ)) (fun _ => r)
def radius (v : Cubic) := max |v 0| (max |v 1| |v 2|)

theorem cube_mem (r : ℕ) (v : Cubic) : v ∈ cube r ↔ radius v ≤ r := by
  simp only [cube,mem_Icc,Pi.le_def,radius,max_le_iff,abs_le]
  constructor
  · exact fun h => ⟨⟨h.1 _,h.2 _⟩,⟨h.1 _,h.2 _⟩,h.1 _,h.2 _⟩
  · intro h
    constructor <;> intro i <;> fin_cases i <;> simp <;> omega

theorem cube_card (r : ℕ) : (cube r).card = (2*r+1)^3 := by
  simp only [cube,Pi.card_Icc,Int.card_Icc,prod_const,card_univ,Fintype.card_fin]
  congr 1
  omega

theorem radius_step {κ : ℝ} (x y : Cubic) (he : cubicK κ x y ≠ 0) :
    -radius x ≤ -radius y + 1 ∧ -radius y ≤ -radius x + 1 := by
  have h : ∃ j, y = x + axis j := by
    by_contra hn
    simp [cubicK,hn] at he
  obtain ⟨i,rfl⟩ := h
  fin_cases i <;> norm_num [radius,axis] <;> simp only [abs_eq_max_neg] <;> omega

def faces (r : ℕ) : Finset (Cubic × Cubic) :=
  ((cube r) ×ˢ (univ : Finset (Fin 3 × Bool))).image fun z =>
    if z.2.2 then (z.1,z.1 + axis z.2.1) else (z.1 - axis z.2.1,z.1)

theorem faces_cover {κ : ℝ} (r : ℕ) (i : Cubic × Cubic)
    (he : edgeWindow (cubicK κ) (cube r) i) : i ∈ faces r := by
  obtain ⟨x,y⟩ := i
  obtain ⟨hc,hn⟩ := he
  have h : ∃ j, y = x + axis j := by
    by_contra ha
    simp [cubicK,ha] at hc
  obtain ⟨j,rfl⟩ := h
  apply mem_image.mpr
  by_cases hx : x ∈ cube r
  · exact ⟨(x,j,true),mem_product.mpr ⟨hx,mem_univ _⟩,rfl⟩
  · have hy : x + axis j ∈ cube r := by
      by_contra hu
      exact hn (iff_of_false hx hu)
    exact ⟨(x + axis j,j,false),mem_product.mpr ⟨hy,mem_univ _⟩,by simp⟩

theorem faces_card (r : ℕ) : (faces r).card ≤ (2*r+1)^3 * 6 := by
  apply card_image_le.trans
  simp [card_product,cube_card]

theorem cube_bound {κ h : ℝ} (hk : 0 ≤ κ) (hp : 0 ≤ h)
    {r d : ℕ} {A : Finset Cubic} (ha : ∀ y ∈ A, radius y + d ≤ r) :
    0 ≤ bulk h (cubicK κ) A - momentAt h (cubicK κ) A (cube r) ∧
    bulk h (cubicK κ) A - momentAt h (cubicK κ) A (cube r) ≤
      (faces r).card * cost h d := by
  apply local_bulk _ hp (cubic_pos hk) (fun y hy => (cube_mem r y).mpr (by have := ha y hy; omega))
    (faces_cover r) (p:=fun x => -radius x) (radius_step (κ:=κ))
  intro i hi y hy
  obtain ⟨hk',hn⟩ := hi
  rw [cube_mem,cube_mem] at hn
  have := ha y hy
  have hu := radius_step _ _ hk'
  omega

end FieldParity.Local
#print axioms FieldParity.Local.cube_card
#print axioms FieldParity.Local.radius_step
#print axioms FieldParity.Local.faces_cover
#print axioms FieldParity.Local.faces_card
#print axioms FieldParity.Local.cube_bound
