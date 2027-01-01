import GlueInternal
/-! The seam mask of a chain with a common axial lift. The piece heights
agree at every joint except one, where the chain has moved exactly one
axial period. This certifies the winding class edge by edge. -/
noncomputable section
namespace FieldGlue
open Finset FieldParity
open scoped Classical
variable {M : ℕ} [NeZero M] {X E : Fin M → Type}
variable {G : Cycle X E} {f : ArcE E → Bool}

theorem winding_of_charts (j : Fin M) (y : ∀ i, Piece (X i) → Bool)
    (bond : ∀ i e, f ⟨i,e⟩ = gradient (G i) (y i) e)
    (jump : ∀ i, y i none = xor (decide (i = j)) (y (i+1) (some none))) :
    Winding G f := by
  have h (i) (u : Piece (X i)) :
      y i u = xor (decide (i = j) && exit _ u) (assemble y (point i u)) := by
    cases u with
    | none => simpa [exit,point,assemble] using jump i
    | some v => simp [exit,point,assemble]
  refine ⟨j,assemble y,?_⟩
  rintro ⟨i,e⟩
  rw [bond]
  simp only [gradient,seam,glue]
  rw [h i ((G i).src e),h i ((G i).dst e)]
  cases decide (i = j) <;> cases exit _ ((G i).src e) <;>
    cases exit _ ((G i).dst e) <;> cases assemble y (point i ((G i).src e)) <;>
    cases assemble y (point i ((G i).dst e)) <;> rfl

def sheet (t : ℕ) (x : ℤ) := decide (x/(t:ℤ)%2 = 1)

theorem sheet_add {t : ℕ} (ht : 0 < t) (x : ℤ) :
    sheet t (x+t) = !sheet t x := by
  unfold sheet
  rw [Int.add_ediv_of_dvd_right (dvd_refl _),Int.ediv_self (by omega : (t:ℤ) ≠ 0)]
  apply Bool.eq_iff_iff.mpr
  simp
  omega

structure Heights (G : Cycle X E) (f : ArcE E → Bool) (t : ℕ) where
  j : Fin M
  H : ∀ i, Piece (X i) → ℤ
  positive : 0 < t
  advance : ∀ i, H i (some none) < H i none
  joints : ∀ i, H i none = H (i+1) (some none) + if i = j then (t:ℤ) else 0
  bond : ∀ i e, f ⟨i,e⟩ =
    xor (sheet t (H i ((G i).src e))) (sheet t (H i ((G i).dst e)))

variable {t : ℕ}
namespace Heights
variable (h : Heights G f t)

include h in
theorem winding : Winding G f := by
  apply winding_of_charts h.j (fun i z => sheet t (h.H i z)) h.bond
  intro i
  rw [h.joints]
  by_cases hi : i = h.j
  · simp [hi,sheet_add h.positive]
  · simp [hi]

def rise (i : Fin M) := h.H i none - h.H i (some none)

theorem sum_rise : ∑ i, (h.rise i:ℝ) = t := by
  have he : ∑ i, h.rise i = (t:ℤ) := by
    unfold rise
    simp_rw [h.joints]
    rw [sum_sub_distrib,sum_add_distrib,
      Fintype.sum_equiv (Equiv.addRight (1 : Fin M)) (fun i => h.H (i+1) (some none))
        (fun i => h.H i (some none)) (fun _ => rfl)]
    simp
  exact_mod_cast he

end Heights
end FieldGlue
#print axioms FieldGlue.winding_of_charts
#print axioms FieldGlue.sheet_add
#print axioms FieldGlue.Heights.winding
#print axioms FieldGlue.Heights.sum_rise

