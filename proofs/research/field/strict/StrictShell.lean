import StrictPhysical

/-! Exact classification of the face periods and a uniform cost gap
for every other nonzero period of the even-sum lattice. -/
open IsingWind.Flat ShapeSymmetry BulkBridge Spin
noncomputable section
namespace DiagonalStrict

def FaceVector (x : Cubic) :=
  (x 0).natAbs ≤ 1 ∧ (x 1).natAbs ≤ 1 ∧ (x 2).natAbs ≤ 1 ∧ length₁ x = 2

variable {p k h : ℝ} (hp : Regime p (bond k) (activity k h))

theorem small_coordinates (hh : 0 ≤ h) {x : Cubic}
    (hx : (physical hp).ξ x < 2*spinMass k h) :
    (x 0).natAbs ≤ 1 ∧ (x 1).natAbs ≤ 1 ∧ (x 2).natAbs ≤ 1 ∧ length₁ x ≤ 2 := by
  have hl : length₁ x ≤ 2 := by
    by_contra! h
    exact hx.not_ge ((far_shell hp hh).1.le.trans ((far_shell hp hh).2 _ h))
  have h (a b c : ℤ) (hc : ρ hp a b c = (physical hp).ξ x) : a.natAbs ≤ 1 := by
    by_contra! h'
    have hb := axis_bound hp a b c
    rw [hc] at hb
    have hm : (2:ℝ) ≤ a.natAbs := by exact_mod_cast (show 2 ≤ a.natAbs from h')
    have he : ρ hp 1 0 0 = spinMass k h := on_axis hp
    have h' := (mul_le_mul_of_nonneg_right hm (axis_pos hp).le).trans hb
    rw [he] at h'
    exact hx.not_ge h'
  have he : ρ hp (x 0) (x 1) (x 2) = (physical hp).ξ x := congrArg (physical hp).ξ (ShapeSymmetry.triple x)
  exact ⟨h _ _ _ he,h _ _ _ ((xy hp _ _ _).trans he),h _ _ _ ((xz hp _ _ _).trans he),hl⟩

theorem small_even (hh : 0 ≤ h) {x : Cubic} (hm : x ∈ D₃) (hn : x ≠ 0)
    (hx : (physical hp).ξ x < 2*spinMass k h) : FaceVector x := by
  obtain ⟨a,b,c,d⟩ := small_coordinates hp hh hx
  have he := some_component hn
  change (x 0 + x 1 + x 2) % 2 = 0 at hm
  refine ⟨a,b,c,?_⟩
  change (x 0).natAbs + (x 1).natAbs + (x 2).natAbs ≤ 2 at d
  change (x 0).natAbs + (x 1).natAbs + (x 2).natAbs = 2
  omega

theorem small_pair (hh : 0 ≤ h) {x : Cubic} {i j : Fin 3} (hne : i ≠ j)
    (hi : (axisBit i).bit x = true) (hj : (axisBit j).bit x = true)
    (hx : (physical hp).ξ x < 2*spinMass k h) : FaceVector x := by
  obtain ⟨a,b,c,d⟩ := small_coordinates hp hh hx
  refine ⟨a,b,c,?_⟩
  change (x 0).natAbs + (x 1).natAbs + (x 2).natAbs ≤ 2 at d
  change (x 0).natAbs + (x 1).natAbs + (x 2).natAbs = 2
  simp only [axisBit,decide_eq_true_eq] at hi hj
  fin_cases i <;> fin_cases j <;> simp at hne hi hj <;> omega

theorem face_cost {x : Cubic} (hx : FaceVector x) :
    (physical hp).ξ x = (physical hp).ξ face := by
  obtain ⟨a,b,c,d⟩ := hx
  change (x 0).natAbs + (x 1).natAbs + (x 2).natAbs = 2 at d
  have h3 (i j l : ℤ) : ρ hp i j |l| = ρ hp i j l := by
    rcases le_total 0 l with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,mirror]
  have he : ρ hp (x 0) (x 1) (x 2) = (physical hp).ξ x := congrArg (physical hp).ξ (ShapeSymmetry.triple x)
  rw [← he,← abs_x hp (x 0),← abs_y hp _ (x 1),← h3 _ _ (x 2)]
  change _ = ρ hp 1 1 0
  have h : (|x 0| = 1 ∧ |x 1| = 1 ∧ |x 2| = 0) ∨
      (|x 0| = 1 ∧ |x 1| = 0 ∧ |x 2| = 1) ∨
      (|x 0| = 0 ∧ |x 1| = 1 ∧ |x 2| = 1) := by
    rw [← Int.natCast_natAbs,← Int.natCast_natAbs,← Int.natCast_natAbs]
    omega
  rcases h with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩ <;> rw [ha,hb,hc]
  · exact yz hp 1 1 0
  exact xz hp 1 1 0

theorem even_minimizers (hh : 0 ≤ h) {x : Cubic} (hm : x ∈ D₃) (hn : x ≠ 0) :
    ((physical hp).ξ x = (physical hp).ξ face ↔ FaceVector x) ∧
    (¬ FaceVector x → 2*spinMass k h ≤ (physical hp).ξ x) := by
  refine ⟨⟨fun he => small_even hp hh hm hn (he.trans_lt (strict hp hh).2),face_cost hp⟩,?_⟩
  intro he
  exact not_lt.mp (fun h => he (small_even hp hh hm hn h))

end DiagonalStrict
#print axioms DiagonalStrict.small_pair
#print axioms DiagonalStrict.face_cost
#print axioms DiagonalStrict.even_minimizers
