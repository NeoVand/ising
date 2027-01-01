import SlabAxis
import CloseStrictDecay

/-! Permuting the axes of the oriented nearest-neighbor Hamiltonian.
For any nonnegative field the axial upper bound then holds with the
maximum of the absolute coordinate distances. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}

def reorder (σ : Equiv.Perm (Fin 3)) : Cubic ≃ Cubic where
  toFun x i := x (σ i)
  invFun x i := x (σ.symm i)
  left_inv x := by ext; simp
  right_inv x := by ext; simp

theorem reorder_axis (σ : Equiv.Perm (Fin 3)) (x : Cubic) (j : Fin 3) :
    reorder σ (x + axis (σ j)) = reorder σ x + axis j := by
  ext i
  change (x+axis (σ j)) (σ i) = x (σ i) + axis j i
  simp [axis]

theorem reorder_bonds (κ : ℝ) (σ : Equiv.Perm (Fin 3)) (x y : Cubic) :
    cubicK κ (reorder σ x) (reorder σ y) = cubicK κ x y := by
  have he : (∃ j, reorder σ y = reorder σ x + axis j) ↔ ∃ j, y = x+axis j := by
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨σ j, (reorder σ).injective (hj.trans (reorder_axis σ x j).symm)⟩
    rintro ⟨j,rfl⟩
    obtain ⟨i,rfl⟩ := σ.surjective j
    exact ⟨i,reorder_axis σ x i⟩
  simp only [cubicK,he]

theorem coordinate_bound (hk : 0 < κ) (hh : 0 ≤ h)
    (x : Cubic) (i : Fin 3) :
    C h (cubicK κ) x 0 ≤ exp (-lengthRate hk hh (axis 0) * (|x i|:ℤ)) := by
  let σ := Equiv.swap 0 i
  have hσ := covariance_equiv h (reorder σ) (reorder_bonds κ σ) x 0
  have h0 : reorder σ 0 = 0 := rfl
  have hi : reorder σ x 0 = x i := by
    change x (Equiv.swap 0 i 0) = _
    rw [Equiv.swap_apply_left]
  rw [← hσ,h0]
  have hr : ((|x i|.toNat:ℕ):ℝ) = (|x i|:ℤ) := by
    exact_mod_cast Int.toNat_of_nonneg (abs_nonneg (x i))
  rw [← hr]
  rcases le_total 0 (x i) with hpos|hneg
  · apply Slabs.axial_bound hk hh
    rw [hi,Pi.zero_apply,zero_add,Int.toNat_of_nonneg (abs_nonneg _),abs_of_nonneg hpos]
  rw [← bulk_neg hk.le hh (reorder σ x)]
  apply Slabs.axial_bound hk hh
  rw [Pi.neg_apply,hi,Pi.zero_apply,zero_add,Int.toNat_of_nonneg (abs_nonneg _),
    abs_of_nonpos hneg]

theorem max_bound (hk : 0 < κ) (hh : 0 ≤ h) (x : Cubic) :
    C h (cubicK κ) x 0 ≤ exp (-lengthRate hk hh (axis 0) * (radius x:ℝ)) := by
  have h : ∃ i : Fin 3, radius x = |x i| := by
    unfold radius
    rcases le_total (max |x 1| |x 2|) |x 0| with h₀ | h₀
    · exact ⟨0,max_eq_left h₀⟩
    rw [max_eq_right h₀]
    rcases le_total |x 1| |x 2| with h₁ | h₁
    · exact ⟨2,max_eq_right h₁⟩
    exact ⟨1,max_eq_left h₁⟩
  obtain ⟨i,hi⟩ := h
  rw [hi]
  exact coordinate_bound hk hh x i

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.reorder_bonds
#print axioms FieldParity.Local.Zero.max_bound
