import RenewDirection
import RenewShift

/-! On a large enough torus the lift of any prescribed displacement
has the exact taxicab distance from the origin. A clipped integer
height avoids choosing a global fundamental domain. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}
variable {V E : Type} [DecidableEq V]
variable {a d : ℝ} {x : Cubic}
open FieldGlue.Box FieldTower
open scoped Fin.CommRing
variable {n R : ℕ}

variable [NeZero n]

def shortLift (R : ℕ) (y : Pt n n n) :=
  ∃ z : Cubic, taxicab z ≤ (R:ℤ) ∧ torusMove 0 (0:Pt n n n) z = y

def liftHeight (R : ℕ) (y : Pt n n n) : ℤ :=
  if h : shortLift R y then taxicab h.choose else R

theorem taxicab_cube {z : Cubic} (hz : taxicab z ≤ (R:ℤ)) : z ∈ cube R := by
  rw [cube_mem,radius]
  unfold taxicab at hz
  simp only [abs_eq_max_neg] at hz ⊢
  omega

theorem lift_height_le (R : ℕ) (y : Pt n n n) : liftHeight R y ≤ R := by
  unfold liftHeight
  split
  · rename_i h
    exact h.choose_spec.1
  exact le_rfl

theorem lift_height_eq (hn : 2*R < n) {z : Cubic} (hz : taxicab z ≤ (R:ℤ)) :
    liftHeight R (torusMove 0 (0:Pt n n n) z) = taxicab z := by
  have h : shortLift R (torusMove 0 (0:Pt n n n) z) := ⟨z,hz,rfl⟩
  rw [liftHeight,dite_eq_left h]
  exact congrArg taxicab (move_inj 0 (0:Pt n n n) hn hn hn
    (taxicab_cube h.choose_spec.1) (taxicab_cube hz) h.choose_spec.2)

theorem lift_height_upper (hn : 2*R < n) (z : Cubic) :
    liftHeight R (torusMove 0 (0:Pt n n n) z) ≤ taxicab z := by
  rcases le_total (taxicab z) (R:ℤ) with h|h
  · exact (lift_height_eq hn h).le
  exact (lift_height_le _ _).trans h

theorem lift_height (hn : 2*R < n) (κ h : ℝ) :
    Height (lattice n (0 : Plane n n) κ h) (liftHeight R) := by
  have hs (u : Cubic) (j : Fin 3) :
      taxicab u ≤ taxicab (u+axis j)+1 ∧ taxicab (u+axis j) ≤ taxicab u+1 :=
    cubic_step 1 u (u+axis j) (by
      rw [cubicK,ite_eq_left (show ∃ i, u + axis j = u + axis i from ⟨j,rfl⟩)]
      norm_num)
  rintro ⟨y,j⟩ _
  change liftHeight R y ≤ liftHeight R (advance 0 y j) + 1 ∧
    liftHeight R (advance 0 y j) ≤ liftHeight R y + 1
  rw [←move_axis]
  constructor
  · by_cases ht : shortLift R (torusMove 0 y (axis j))
    · obtain ⟨v,hv,he⟩ := ht
      have hy : torusMove 0 (0:Pt n n n) (v-axis j) = y := by
        rw [sub_eq_add_neg,←move_add,he,move_add,add_neg_cancel,move_zero]
      rw [←he,lift_height_eq hn hv,←hy]
      apply (lift_height_upper hn _).trans
      simpa using (hs (v-axis j) j).1
    rw [show liftHeight R (torusMove 0 y (axis j)) = R from dite_eq_right ht]
    exact (lift_height_le R y).trans (by omega)
  by_cases ht : shortLift R y
  · obtain ⟨v,hv,rfl⟩ := ht
    rw [move_add,lift_height_eq hn hv]
    exact (lift_height_upper hn _).trans (hs v j).2
  rw [show liftHeight R y = R from dite_eq_right ht]
  exact (lift_height_le R _).trans (by omega)

theorem lift_separation (hn : 2*(taxicab x).toNat < n) :
    liftHeight (taxicab x).toNat (0 : Pt n n n) + ((taxicab x).toNat:ℤ) ≤
      liftHeight (taxicab x).toNat (torusMove 0 (0:Pt n n n) x) := by
  have ht : ((taxicab x).toNat:ℤ) = taxicab x :=
    Int.toNat_of_nonneg (by unfold taxicab; positivity)
  have hz := lift_height_eq hn (z:=0) (by simp [taxicab])
  rw [move_zero,show taxicab 0 = 0 by simp [taxicab]] at hz
  rw [hz,zero_add,lift_height_eq hn ht.ge,ht]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.lift_height
#print axioms FieldParity.Local.Zero.lift_separation
