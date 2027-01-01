import ConePhysical

/-! Finite marked disintegration for arbitrary real observables of the
entire three-state component, including observables of its cardinality. -/
noncomputable section
open Finset IsingCover FieldParity FieldParity.Local
open scoped Classical
namespace ConeMass
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (G : Graph V E) {M : Finset V} {u : V}

private theorem collect {I Y : Type} [Fintype I] [Fintype Y] [DecidableEq I]
    (P : Y → Prop) [DecidablePred P] (m : Y → I) (w : Y → ℝ) (f : I → ℝ) :
    (∑ i, f i * ∑ y : Y with P y ∧ m y = i, w y) =
      ∑ y : Y with P y, f (m y) * w y := by
  simp only [sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  by_cases h : P y
  · simp [h]
  simp [h]

theorem weighted (hu : u ∈ M) (f : Mark V E → ℝ) :
    (∑ x ∈ univ.filter (Valid G M), f x * weight G x) =
    (∑ z : Config V E with event G M u z,
      f (recoverMark G u z) * FieldParity.mass G z) / G.Z^2 := by
  refine Eq.trans (collect (Valid G M) id (weight G) f).symm ?_
  rw [←collect (event G M u) (recoverMark G u) (FieldParity.mass G) f,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc,←div_eq_mul_inv]
  apply congrArg (f i * ·)
  have he := disintegrate G hu (fun x => x = i)
  unfold Chart.mass at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply sum_congr _ (fun _ _ => rfl)
    ext
    simp
  apply congrArg (·/G.Z^2)
  apply sum_congr _ (fun _ _ => rfl)
  ext
  simp

end ConeMass
#print axioms ConeMass.weighted
