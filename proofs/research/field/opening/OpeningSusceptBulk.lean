import OpeningSusceptCube
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Pass the weighted bound from finite free-boundary spin sums to
the bulk limit. The limit is taken only on fixed finite test sets. -/
noncomputable section
namespace FieldParity.Local.Suscept
open IsingCover Finset Real IsingWind.Flat TilePressure Filter Topology
open scoped Classical
variable {Λ : Finset Cubic} {κ d : ℝ}

theorem pair_read (h0 : (0:Cubic) ∈ Λ) (y : Λ) :
    momentAt 0 (cubicK κ) (pair y.val 0) Λ =
      avg (boxNet 0 (cubicK κ) Λ) (pair ⟨0,h0⟩ y) := by
  have hi : pair y.val 0 ⊆ Λ := by
    unfold pair
    split
    · exact empty_subset _
    exact insert_subset y.property (singleton_subset_iff.mpr h0)
  have he : (pair y.val 0).subtype (· ∈ Λ) = pair (⟨0,h0⟩ : Λ) y := by
    ext v
    rw [mem_subtype]
    have heq : (⟨0,h0⟩ : Λ) = y ↔ y.val = 0 := Subtype.ext_iff.trans eq_comm
    unfold pair
    simp only [heq]
    split
    · simp
    simp only [mem_insert,mem_singleton,Subtype.ext_iff]
    exact or_comm
  rw [momentAt,ite_eq_left hi,he]

theorem finite_bound (hk : 0 ≤ κ) (hd : 0 ≤ d) (hs : 5*tanh κ * exp d < 1)
    (h0 : (0:Cubic) ∈ Λ) :
    (∑ y ∈ Λ, tilt d y * momentAt 0 (cubicK κ) (pair y 0) Λ) ≤
      1 + 6 * tail κ (exp d) := by
  rw [← sum_attach]
  apply le_trans _ (cube_bound hk hd hs h0)
  apply le_of_eq
  apply sum_congr (by ext; simp)
  intro y _
  rw [pair_read h0 y]

theorem positive (hk : 0 ≤ κ) (y : Cubic) :
    0 ≤ bulk 0 (cubicK κ) (pair y 0) := by
  apply ge_of_tendsto (limit 0 _ le_rfl (cubic_pos hk) _)
  exact Eventually.of_forall (fun Λ => local_nonneg _ _ le_rfl (cubic_pos hk) _ Λ)

theorem limit_bound (hk : 0 ≤ κ) (hd : 0 ≤ d) (hs : 5*tanh κ * exp d < 1)
    (s : Finset Cubic) :
    (∑ y ∈ s, tilt d y * bulk 0 (cubicK κ) (pair y 0)) ≤ 1 + 6 * tail κ (exp d) := by
  have ht := tendsto_finsetSum (s:=s) (fun y _ =>
    (limit 0 (cubicK κ) le_rfl (cubic_pos hk) (pair y 0)).const_mul (tilt d y))
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop (insert (0:Cubic) s)] with Λ hL
  obtain ⟨h0,hS⟩ := insert_subset_iff.mp hL
  apply le_trans _ (finite_bound hk hd hs h0)
  exact sum_le_sum_of_subset_of_nonneg hS (fun y _ _ =>
    mul_nonneg (exp_pos _).le (local_nonneg _ _ le_rfl (cubic_pos hk) _ Λ))

end FieldParity.Local.Suscept
#print axioms FieldParity.Local.Suscept.pair_read
#print axioms FieldParity.Local.Suscept.finite_bound
#print axioms FieldParity.Local.Suscept.positive
#print axioms FieldParity.Local.Suscept.limit_bound
