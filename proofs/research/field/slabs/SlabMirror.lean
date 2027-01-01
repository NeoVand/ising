import LocalResults

/-! Slab estimates for the physical cubic lattice. -/
noncomputable section
namespace FieldParity.Local.Slabs
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h : ℝ}

def reflect (x : Cubic) : Cubic := fun i => if i = 0 then x i else -(x i)

theorem invol : Function.Involutive reflect := by
  intro x
  ext i
  by_cases he : i = 0 <;> simp [reflect,he]

def mir : Cubic ≃ Cubic := ⟨reflect,reflect,invol,invol⟩

def orient (κ : ℝ) (u v : Cubic) :=
  if u 0 = v 0 then cubicK κ v u else cubicK κ u v

theorem reflected (κ : ℝ) (u v : Cubic) :
    cubicK κ (mir u) (mir v) = orient κ u v := by
  have ha (a b : Cubic) (i : Fin 3) :
      b = a + axis i ↔ b 0 = a 0 + (axis i) 0 ∧ b 1 = a 1 + (axis i) 1 ∧
        b 2 = a 2 + (axis i) 2 := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl,rfl⟩
    rintro ⟨h₀,h₁,h₂⟩
    ext j
    fin_cases j
    · exact h₀
    · exact h₁
    exact h₂
  have he : (∃ i, mir v = mir u + axis i) ↔
      if u 0 = v 0 then (∃ i, u = v + axis i) else (∃ i, v = u + axis i) := by
    simp only [Fin.exists_fin_succ,Fin.exists_fin_zero,ha]
    norm_num [show ∀ x, mir x = reflect x from fun x => rfl,reflect,axis]
    split <;> omega
  unfold orient cubicK
  simp only [he]
  split <;> simp_all

theorem orient_weights (κ h : ℝ) (Λ : Finset Cubic) (s : Spin Λ) :
    (boxNet h (orient κ) Λ).weight s = (boxNet h (cubicK κ) Λ).weight s := by
  rw [Graph.weight,Graph.weight]
  apply congrArg ((∏ v : Λ, field h (s v)) * ·)
  let f := fun i : Λ × Λ => if i.1.val 0 = i.2.val 0 then i.swap else i
  have hi : Function.Involutive f := by
    intro i
    by_cases he : i.1.val 0 = i.2.val 0
    · rw [show f i = i.swap by simp [f,he]]
      exact (ite_eq_left he.symm).trans (Prod.swap_swap _)
    simp [f,he]
  let e : Λ × Λ ≃ Λ × Λ := ⟨f,f,hi,hi⟩
  apply Fintype.prod_equiv e
  intro i
  by_cases he : i.1.val 0 = i.2.val 0
  · have ht : e i = i.swap := ite_eq_left he
    rw [ht]
    change interaction (orient κ i.1.val i.2.val) _ _ = _
    rw [orient,ite_eq_left he]
    change interaction _ (s i.1) (s i.2) = interaction _ (s i.2) (s i.1)
    unfold interaction
    rw [mul_right_comm]
    rfl
  have ht : e i = i := ite_eq_right he
  rw [ht]
  change interaction (orient κ i.1.val i.2.val) _ _ = _
  rw [orient,ite_eq_right he]
  rfl

theorem orient_bulk (κ h : ℝ) (D : Finset Cubic) :
    bulk h (orient κ) D = bulk h (cubicK κ) D := by
  unfold bulk momentAt avg spinSum Graph.Z
  simp_rw [orient_weights]

end FieldParity.Local.Slabs
#print axioms FieldParity.Local.Slabs.orient_bulk
#print axioms FieldParity.Local.Slabs.reflected
