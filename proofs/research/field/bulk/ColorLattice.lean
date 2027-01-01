import ColorBound
import ChainGrid
noncomputable section
open IsingCover IsingCover.Periodic IsingWind IsingWind.Flat TilePressure
open Real Finset Filter Topology
open scoped Classical
namespace FieldColor

variable {n : ℕ} [NeZero n] {Γ : AddSubgroup Cubic}

theorem avoid (D : Finset (Cubic ⧸ Γ)) (hd : D.card < n)
    (p : (Cubic ⧸ Γ) → Grid n) :
    ∃ a : Grid n, ∀ x ∈ D, ∀ i, (p x + a) i ≠ -1 := by
  have h (i : Fin 3) : ∃ y : ZMod n, y ∉ D.image (fun x => -1 - p x i) := by
    by_contra! he
    have hm : (univ : Finset (ZMod n)) ⊆ D.image (fun x => -1 - p x i) := fun x _ => he x
    have := (card_le_card hm).trans card_image_le
    rw [card_univ,ZMod.card] at this
    omega
  choose a ha using h
  refine ⟨a,fun x hx i he => ha i (mem_image.mpr ⟨x,hx,?_⟩)⟩
  exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans he)).symm

theorem seam_local (hΓ : Γ ≤ (reduce n).ker) (c : Character Γ) (k : Fin 3 → ℝ) (h : ℝ) :
    Local (lattice Γ axis k h) (c.seam axis) n := by
  intro D hd
  obtain ⟨a,ha⟩ := avoid D hd (down hΓ)
  let z := fun x => place (down hΓ x + a)
  let u := fun x => rep Γ x - z x
  refine ⟨fun x => c.sheet (u x),?_⟩
  rintro ⟨x,i⟩ hx _
  let y := x + proj Γ (axis i)
  have hz : z y = z x + axis i := by
    unfold z y
    rw [map_add,add_right_comm]
    exact place_step _ _ (ha x hx i)
  let d := rep Γ x + axis i - rep Γ y
  have hm : d ∈ Γ := (proj_eq Γ).mp (by rw [map_add,proj_rep,proj_rep])
  have hu : u y + d = u x := by unfold u d; rw [hz]; abel
  have hh := c.period hm (u y)
  rw [hu] at hh
  change c.sheet (rep Γ x + axis i) = xor (c.sheet (u x)) (c.sheet (u y))
  have he : c.sheet (rep Γ x + axis i) = c.bit d := by
    unfold Character.sheet Character.displacement
    rw [map_add,proj_rep]
  rw [he,hh]
  cases c.bit d <;> cases c.sheet (u y) <;> rfl

omit [NeZero n] in
theorem scaled (Δ : AddSubgroup Cubic) (hn : 0 < n) :
    family Δ n ≤ (reduce n).ker := by
  rw [reduce_kernel]
  rintro x ⟨w,_,rfl⟩
  rw [size_eq hn]
  exact ⟨_,rfl⟩

end FieldColor
#print axioms FieldColor.avoid
#print axioms FieldColor.seam_local
#print axioms FieldColor.scaled
