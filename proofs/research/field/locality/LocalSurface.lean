import LocalCube
noncomputable section
namespace FieldParity.Local
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open WindingBand SpinOverlap
open scoped Classical

/-- Index the six faces with the two unconstrained coordinates. -/
def tile (j : Fin 3) (z : ℤ) (v : Offset) : Cubic :=
  if j = 0 then ![z,v.1,v.2] else if j = 1 then ![v.1,z,v.2] else ![v.1,v.2,z]

def square (r : ℕ) : Finset Offset :=
  (Icc (-(r:ℤ)) r) ×ˢ (Icc (-(r:ℤ)) r)

theorem square_card (r : ℕ) : (square r).card = (2*r+1)^2 := by
  simp only [square,card_product,Int.card_Icc,sq]
  congr 1 <;> omega

def sides (r : ℕ) :=
  ((square r) ×ˢ (univ : Finset (Fin 3 × Bool))).image fun z =>
    let j := z.2.1
    if z.2.2 then (tile j r z.1,tile j r z.1 + axis j)
    else (tile j (-(r:ℤ)) z.1 - axis j,tile j (-(r:ℤ)) z.1)

theorem sides_card (r : ℕ) : (sides r).card ≤ (2*r+1)^2 * 6 := by
  apply card_image_le.trans
  simp [card_product,square_card]

theorem read_tile {r : ℕ} {x : Cubic} (hx : x ∈ cube r) (j : Fin 3) :
    ∃ v ∈ square r, tile j (x j) v = x := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hx
  have he (a b : Fin 3) : (x a,x b) ∈ square r :=
    mem_product.mpr ⟨mem_Icc.mpr ⟨ha a,hb a⟩,mem_Icc.mpr ⟨ha b,hb b⟩⟩
  fin_cases j
  · refine ⟨_,he 1 2,?_⟩
    ext i; fin_cases i <;> rfl
  · refine ⟨_,he 0 2,?_⟩
    ext i; fin_cases i <;> rfl
  · refine ⟨_,he 0 1,?_⟩
    ext i; fin_cases i <;> rfl

theorem sides_cover {κ : ℝ} (r : ℕ) (i : Cubic × Cubic)
    (he : edgeWindow (cubicK κ) (cube r) i) : i ∈ sides r := by
  obtain ⟨x,y⟩ := i
  obtain ⟨hc,hn⟩ := he
  have h : ∃ j, y = x + axis j := by
    by_contra ha
    simp [cubicK,ha] at hc
  obtain ⟨j,rfl⟩ := h
  apply mem_image.mpr
  by_cases hx : x ∈ cube r
  · have hy : x + axis j ∉ cube r := fun h' => hn (iff_of_true hx h')
    obtain ⟨v,hv,he⟩ := read_tile hx j
    have hj : x j = r := by
      by_contra hj
      apply hy
      obtain ⟨ha,hb⟩ := mem_Icc.mp hx
      rw [cube,mem_Icc,Pi.le_def,Pi.le_def]
      constructor <;> intro i <;> specialize ha i <;> specialize hb i <;>
        by_cases h : i = j <;> simp [axis,h] at ha hb ⊢ <;> omega
    rw [hj] at he
    refine ⟨(v,j,true),mem_product.mpr ⟨hv,mem_univ _⟩,?_⟩
    simp [he]
  · have hy : x + axis j ∈ cube r := by
      by_contra hu
      exact hn (iff_of_false hx hu)
    obtain ⟨v,hv,he⟩ := read_tile hy j
    have hj : (x + axis j) j = -(r:ℤ) := by
      by_contra hj
      apply hx
      obtain ⟨ha,hb⟩ := mem_Icc.mp hy
      rw [cube,mem_Icc,Pi.le_def,Pi.le_def]
      simp [axis] at hj
      constructor <;> intro i <;> specialize ha i <;> specialize hb i <;>
        by_cases h : i = j <;> simp [axis,h] at ha hb ⊢ <;> omega
    rw [hj] at he
    refine ⟨(v,j,false),mem_product.mpr ⟨hv,mem_univ _⟩,?_⟩
    simp [he]

theorem surface_bound {κ h : ℝ} (hk : 0 ≤ κ) (hp : 0 ≤ h)
    {r d : ℕ} {A : Finset Cubic} (ha : ∀ y ∈ A, radius y + d ≤ r) :
    0 ≤ bulk h (cubicK κ) A - momentAt h (cubicK κ) A (cube r) ∧
    bulk h (cubicK κ) A - momentAt h (cubicK κ) A (cube r) ≤
      (sides r).card * cost h d := by
  apply local_bulk _ hp (cubic_pos hk) (fun y hy => (cube_mem r y).mpr (by have := ha y hy; omega))
    (sides_cover r) (p:=fun x => -radius x) (radius_step (κ:=κ))
  intro i hi y hy
  obtain ⟨hk',hn⟩ := hi
  rw [cube_mem,cube_mem] at hn
  have := ha y hy
  have hu := radius_step _ _ hk'
  omega

theorem moment_le (h : ℝ) (k : Cubic → Cubic → ℝ) (A : Finset Cubic) :
    bulk h k A ≤ 1 := by
  apply ciSup_le
  intro Λ
  unfold momentAt
  split
  · exact (div_le_one (boxNet h k Λ).Z_pos).mpr ((le_abs_self _).trans (sum_bound _ _))
  · exact zero_le_one

theorem abs_error {x y a b c d M : ℝ} (hx : 0 ≤ x-a) (hx' : x-a ≤ M)
    (hy : 0 ≤ y-b) (hy' : y-b ≤ M) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : x ≤ 1) (hv : y ≤ 1)
    (hc : 0 ≤ c-d) (hc' : c-d ≤ M) :
    |(c-x*y) - (d-a*b)| ≤ 2*M := by
  have h₁ := mul_le_mul_of_nonneg_right hx' (show 0 ≤ y by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hy' ha
  have h₃ := mul_le_mul_of_nonneg_left hv (show 0 ≤ M by linarith)
  have h₄ := mul_le_mul_of_nonneg_left (show a ≤ 1 by linarith) (show 0 ≤ M by linarith)
  have h₅ := mul_le_mul (sub_nonneg.mp hx) (sub_nonneg.mp hy) hb (by linarith)
  rw [abs_le]
  constructor <;> nlinarith

theorem covariance_error {κ h : ℝ} (hk : 0 ≤ κ) (hp : 0 ≤ h)
    {r d : ℕ} {x y : Cubic} (hx : radius x + d ≤ r) (hy : radius y + d ≤ r) :
    |C h (cubicK κ) x y - CAt h (cubicK κ) x y (cube r)| ≤
      2 * ((sides r).card * cost h d) := by
  obtain ⟨ha,hb⟩ := surface_bound hk hp (r:=r) (d:=d) (A:={x}) (by simpa using hx)
  obtain ⟨hc,hd⟩ := surface_bound hk hp (r:=r) (d:=d) (A:={y}) (by simpa using hy)
  have hf : ∀ z ∈ pair x y, radius z + d ≤ r := by
    unfold pair
    split
    · simp
    · simp [hx,hy]
  obtain ⟨he,hj⟩ := surface_bound hk hp hf
  exact abs_error ha hb hc hd (local_nonneg _ _ hp (cubic_pos hk) _ _)
    (local_nonneg _ _ hp (cubic_pos hk) _ _) (moment_le _ _ _) (moment_le _ _ _) he hj

end FieldParity.Local
#print axioms FieldParity.Local.square_card
#print axioms FieldParity.Local.sides_card
#print axioms FieldParity.Local.sides_cover
#print axioms FieldParity.Local.surface_bound
#print axioms FieldParity.Local.covariance_error
