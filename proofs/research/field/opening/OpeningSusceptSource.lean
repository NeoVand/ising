import OpeningSusceptibility
import LocalShell

/-! An explicit thermal regime for the zero-field Hamiltonian expansion.
Cutting at the first shell outside the chosen cube bounds its discarded
mass uniformly in the second endpoint. -/
noncomputable section
namespace FieldParity.Local
open IsingCover Finset Real IsingWind.Flat Filter Topology
open scoped Classical

variable {κ d : ℝ} {x : Cubic}

theorem two_diagonal (hk : 0 ≤ κ) : two κ 0 0 = 1 := by
  have h : Tendsto (momentAt 0 (cubicK κ) (pair 0 0)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards with Λ
    have hz := (boxNet 0 (cubicK κ) Λ).Z_pos
    have h₀ : (∅ : Finset Cubic).subtype (· ∈ Λ) = ∅ := by ext; simp
    have h₁ : spinSum (boxNet 0 (cubicK κ) Λ) ∅ = (boxNet 0 (cubicK κ) Λ).Z := by
      simp [spinSum,monomial,Graph.Z]
    rw [momentAt,show pair (0:Cubic) 0 = ∅ by simp [pair],ite_eq_left (empty_subset _),
      h₀,avg,h₁,div_self hz.ne']
  exact tendsto_nhds_unique (limit 0 _ le_rfl (cubic_pos hk) _) h

theorem finite_tail_zero (hk : 0 ≤ κ) (hd : 0 ≤ d) (hs : 5*tanh κ*exp d < 1)
    {r : ℕ} (S : Finset Cubic) (ho : ∀ y ∈ S, y ∉ cube r) :
    (∑ y ∈ S, two κ 0 y) ≤
      (6 * (tanh κ / (1 - 5*tanh κ*exp d))) * exp (-d*r) := by
  have h0 : (0:Cubic) ∉ S := fun h => ho 0 h (by simp [cube_mem,radius])
  have hu := Suscept.limit_bound hk hd hs (insert 0 S)
  change ∑ y ∈ insert 0 S, Suscept.tilt d y * two κ 0 y ≤ _ at hu
  rw [Finset.sum_insert h0,two_diagonal hk,show Suscept.tilt d 0 = 1 by simp [Suscept.tilt,taxicab],
    one_mul,add_le_add_iff_left] at hu
  have he : exp (d*((r:ℝ)+1)) * (∑ y ∈ S, two κ 0 y) ≤ 6 * Suscept.tail κ (exp d) := by
    rw [mul_sum]
    apply le_trans _ hu
    apply sum_le_sum
    intro y hy
    have hv := ho y hy
    rw [cube_mem] at hv
    have hl : (r:ℤ)+1 ≤ taxicab y := by
      unfold radius at hv
      unfold taxicab
      simp only [abs_eq_max_neg] at hv ⊢
      omega
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) hd))
      (two_nonneg hk le_rfl _)
  apply le_of_mul_le_mul_left _ (exp_pos (d*((r:ℝ)+1)))
  apply he.trans
  unfold Suscept.tail
  rw [mul_left_comm,← exp_add,show d*((r:ℝ)+1) + -d*r = d by ring]
  exact le_of_eq (by ring)

theorem zero_field_remainder (hk : 0 ≤ κ) (hd : 0 ≤ d) (hs : 5*tanh κ*exp d < 1)
    (hx : x ≠ 0) (r : ℕ) :
    0 ≤ C 0 (cubicK κ) x 0 - partialMass κ 0 x r ∧
    C 0 (cubicK κ) x 0 - partialMass κ 0 x r ≤
      (6 * (tanh κ / (1 - 5*tanh κ*exp d))) * exp (-d*r) := by
  refine ⟨sub_nonneg.mpr (partial_le hk le_rfl hx _),?_⟩
  apply (shell_bound hk le_rfl hx r).trans
  apply le_trans _ (finite_tail_zero hk hd hs (shell r) (fun _ h => (mem_sdiff.mp h).2))
  exact sum_le_sum fun y _ => mul_le_of_le_one_left (two_nonneg hk le_rfl y) (moment_le _ _ _)

end FieldParity.Local
#print axioms FieldParity.Local.two_diagonal
#print axioms FieldParity.Local.finite_tail_zero
#print axioms FieldParity.Local.zero_field_remainder
