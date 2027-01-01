import LocalHamiltonian
noncomputable section
namespace FieldParity.Local
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical

def oneEdge (x : Cubic) : Pattern where
  sites := {0,x}
  state i := if i = (0,x) then some true else none
  confined := by
    intro i hi
    by_cases h : i = (0,x)
    · simp [h]
    simp [h] at hi

theorem single_entry (x : Cubic) (f : Cubic × Cubic → State → ℝ)
    (h : ∀ i, f i none = 1) :
    (∏ i ∈ (oneEdge x).sites ×ˢ (oneEdge x).sites, f i ((oneEdge x).state i)) =
      f (0,x) (some true) := by
  rw [prod_eq_single_of_mem (0,x) (by simp [oneEdge])]
  · simp [oneEdge]
  intro i _ hi
  simp [oneEdge,hi,h]

theorem single_legal (x : Cubic) : (oneEdge x).legal x 0 := by
  refine ⟨by simp [oneEdge],by simp [oneEdge],?_,?_⟩
  · let a : (oneEdge x).sites := ⟨0,by simp [oneEdge]⟩
    let b : (oneEdge x).sites := ⟨x,by simp [oneEdge]⟩
    let G := boxNet 0 (cubicK 0) (oneEdge x).sites
    let O := ConeMass.occupied ((oneEdge x).readAt (oneEdge x).sites).2
    have he : ConeMass.Path G O a b := by
      refine ConeMass.Path.step (G:=G) (O:=O) (a,b) ?_
      simp [O,ConeMass.occupied,Pattern.readAt,valPair,a,b,oneEdge]
    have hr (i : (oneEdge x).sites) : ConeMass.Path G O a i := by
      have h : i.val = 0 ∨ i.val = x := by simpa [oneEdge] using i.property
      rcases h with h|h
      · rw [show i = a from Subtype.ext h]
        exact .refl _
      · rwa [show i = b from Subtype.ext h]
    exact fun v w => (hr v).symm.trans (hr w)
  intro s
  exact (single_entry x (fun i z => phase z (xor (s i.1) (s i.2))) (by intro; rfl)).trans
    ((ε_xor _ _).trans (mul_comm _ _))

theorem neighbor_positive {κ h : ℝ} (hk : 0 < κ) (hh : 0 ≤ h) (j : Fin 3) :
    0 < C h (cubicK κ) (axis j) 0 := by
  have hx : axis j ≠ 0 := by
    intro he
    have := congrFun he j
    simp [axis] at this
  let z : Source (axis j) := ⟨oneEdge _, single_legal _⟩
  have hu := source_upper hk.le hh hx {z}
  rw [sum_singleton] at hu
  apply lt_of_lt_of_le _ hu
  change 0 < (oneEdge (axis j)).weight κ h
  have ht : 0 < tau κ h (oneEdge (axis j)).sites := by
    obtain ⟨a,ha,he⟩ := tau_limit hk.le hh (oneEdge (axis j)).sites
    rwa [tau,he.limUnder_eq]
  have he : (oneEdge (axis j)).raw κ = sinh (2*κ) := by
    rw [Pattern.raw,single_entry _ (fun i z => c (cubicK κ i.1 i.2) z) (by intro; rfl)]
    have hK : cubicK κ 0 (axis j) = κ :=
      ite_eq_left ⟨j,by simp⟩
    exact congrArg (fun t => sinh (2*t)) hK
  rw [Pattern.weight,he,internal]
  have hp := sinh_pos_iff.mpr (by positivity : 0 < 2*κ)
  positivity

end FieldParity.Local
#print axioms FieldParity.Local.single_entry
#print axioms FieldParity.Local.single_legal
#print axioms FieldParity.Local.neighbor_positive
