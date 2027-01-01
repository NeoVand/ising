import OpeningSusceptBulk

/-! Explicit zero-field susceptibility and exponential moment bounds.
Choose a positive d with 5 tanh κ exp d < 1 to obtain exponential
summability throughout the strict high-temperature interval. -/
noncomputable section
namespace FieldParity.Local
open IsingCover Finset Real IsingWind.Flat Filter Topology
open scoped Classical

theorem susceptibility_moment {κ d : ℝ} (hk : 0 ≤ κ) (hd : 0 ≤ d)
    (hs : 5 * tanh κ * exp d < 1) :
    Summable (fun y : Cubic => exp (d * (taxicab y:ℝ)) * bulk 0 (cubicK κ) (pair y 0)) ∧
    (∑' y : Cubic, exp (d * (taxicab y:ℝ)) * bulk 0 (cubicK κ) (pair y 0)) ≤
      1 + 6 * (tanh κ * exp d / (1 - 5 * tanh κ * exp d)) := by
  have h := summable_of_sum_le (f := fun y : Cubic =>
    Suscept.tilt d y * bulk 0 (cubicK κ) (pair y 0))
    (fun y => mul_nonneg (exp_pos _).le (Suscept.positive hk y)) (Suscept.limit_bound hk hd hs)
  exact ⟨h,h.tsum_le_of_sum_le (Suscept.limit_bound hk hd hs)⟩

theorem exponential_susceptibility {κ : ℝ} (hk : 0 ≤ κ) (hs : 5 * tanh κ < 1) :
    ∃ d : ℝ, 0 < d ∧
    Summable (fun y : Cubic => exp (d * (taxicab y:ℝ)) * bulk 0 (cubicK κ) (pair y 0)) := by
  have hc : Continuous (fun d : ℝ => 5 * tanh κ * exp d) := by fun_prop
  have ht : ∀ᶠ d : ℝ in 𝓝[>] 0, 5 * tanh κ * exp d < 1 :=
    (hc.continuousAt.continuousWithinAt).eventually (gt_mem_nhds (by simpa using hs))
  obtain ⟨d,hd,hd'⟩ := (ht.and self_mem_nhdsWithin).exists
  exact ⟨d,hd',(susceptibility_moment hk (le_of_lt hd') hd).1⟩

theorem susceptibility_bound {κ : ℝ} (hk : 0 ≤ κ) (hs : 5 * tanh κ < 1) :
    Summable (fun y : Cubic => bulk 0 (cubicK κ) (pair y 0)) ∧
    (∑' y : Cubic, bulk 0 (cubicK κ) (pair y 0)) ≤ 1 + 6 * (tanh κ / (1-5*tanh κ)) := by
  simpa using susceptibility_moment hk (d:=0) le_rfl (by simpa using hs)

theorem small_susceptibility {κ : ℝ} (hk : 0 ≤ κ) (hs : 6 * Real.tanh κ < 1) :
    Summable (fun y : Cubic => bulk 0 (cubicK κ) (pair y 0)) :=
  (susceptibility_bound hk (by linarith [Suscept.tanh_nn hk])).1

end FieldParity.Local
#print axioms FieldParity.Local.susceptibility_moment
#print axioms FieldParity.Local.exponential_susceptibility
#print axioms FieldParity.Local.susceptibility_bound
#print axioms FieldParity.Local.small_susceptibility
