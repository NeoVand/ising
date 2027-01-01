import ColorRect
noncomputable section
open IsingCover IsingCover.Periodic IsingWind IsingWind.Flat TilePressure
open Real Finset Filter Topology
open scoped Classical
namespace FieldColor

open TransferBridge (rect rect_period)
variable {m n : ℕ} [NeZero m] [NeZero n]

theorem motion (i : Fin 3) : axialMap (axis i) = axis 0 ∨ axialMap (axis i) = 0 := by
  fin_cases i
  · left; ext j; fin_cases j <;> rfl
  · right; ext j; fin_cases j <;> rfl
  · right; ext j; fin_cases j <;> rfl

theorem cylinder_local (k : Fin 3 → ℝ) (h : ℝ) :
    Local (lattice (rect m n) axis k h) ((along m n).seam axis) m := by
  intro D hd
  let Γ := rect m n
  let c := expand DiagonalStrict.firstBit m
  let p := fun x => reduce m (axialMap (rep Γ x))
  obtain ⟨a,ha⟩ := avoid D hd p
  let z := fun x => place (p x + a)
  let u := fun x => axialMap (rep Γ x) - z x
  refine ⟨fun x => c.sheet (u x),?_⟩
  rintro ⟨x,i⟩ hx _
  let y := x + proj Γ (axis i)
  let d := rep Γ x + axis i - rep Γ y
  have hm : d ∈ Γ := (proj_eq Γ).mp (by rw [map_add,proj_rep,proj_rep])
  have hp : p y = p x + reduce m (axialMap (axis i)) := by
    have he := scaled ⊤ (NeZero.pos m) (projection hm)
    rw [AddMonoidHom.mem_ker] at he
    unfold d at he
    rw [map_sub,map_add,map_sub,map_add,sub_eq_zero] at he
    exact he.symm
  have hz : z y = z x + axialMap (axis i) := by
    unfold z
    rw [hp,add_right_comm (p x)]
    rcases motion i with ht|ht
    · rw [ht]
      exact place_step _ _ (ha x hx 0)
    · simp [ht]
  have hu : u y + axialMap d = u x := by
    unfold u d
    rw [hz,map_sub,map_add]
    abel
  have hh := c.period (projection hm) (u y)
  rw [hu] at hh
  change (along m n).sheet (rep Γ x + axis i) = xor (c.sheet (u x)) (c.sheet (u y))
  have he : (along m n).sheet (rep Γ x + axis i) = c.bit (axialMap d) := by
    unfold Character.sheet Character.displacement
    rw [map_add,proj_rep]
    rfl
  rw [he,hh]
  cases c.bit (axialMap d) <;> cases c.sheet (u y) <;> rfl

end FieldColor
#print axioms FieldColor.motion
#print axioms FieldColor.cylinder_local
