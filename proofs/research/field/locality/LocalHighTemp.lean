import LocalCriterion
import OpeningSusceptibility
noncomputable section
namespace FieldParity.Local
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open WindingBand SpinOverlap
open scoped Classical

variable {κ d : ℝ} {x : Cubic}

theorem weighted_shell (hk : 0 ≤ κ) (hd : 0 ≤ d) (hs : 5*tanh κ * exp d < 1)
    (x : Cubic) (r : ℕ) :
    ∑ y ∈ shell r, contact κ 0 x y ≤
      (1 + 6 * Suscept.tail κ (exp d)) * exp (-d * ((r:ℝ)+1)) := by
  have ht := Suscept.limit_bound hk hd hs (shell r)
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (exp_pos _).le)
  rw [sum_mul]
  apply sum_le_sum
  intro y hy
  have h₁ := (Finset.mem_sdiff.mp hy).2
  rw [cube_mem] at h₁
  have h₂ : radius y ≤ taxicab y := by
    unfold radius taxicab
    simp only [abs_eq_max_neg]
    omega
  have h₃ : (r:ℝ)+1 ≤ (taxicab y:ℝ) := by
    exact_mod_cast (show (r:ℤ)+1 ≤ taxicab y by omega)
  have hz : 1 ≤ Suscept.tilt d y * exp (-d * ((r:ℝ)+1)) := by
    rw [Suscept.tilt,←exp_add,one_le_exp_iff]
    linarith [mul_le_mul_of_nonneg_left h₃ hd]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((moment_le _ _ _).trans hz) (Suscept.positive hk y)

theorem zero_remainder (hk : 0 ≤ κ) (hd : 0 ≤ d) (hs : 5*tanh κ * exp d < 1)
    (hx : x ≠ 0) (r : ℕ) :
    0 ≤ C 0 (cubicK κ) x 0 - partialMass κ 0 x r ∧
    C 0 (cubicK κ) x 0 - partialMass κ 0 x r ≤
      (1 + 6 * Suscept.tail κ (exp d)) * exp (-d * ((r:ℝ)+1)) :=
  ⟨sub_nonneg.mpr (partial_le hk le_rfl hx r),
    (shell_bound hk le_rfl hx r).trans (weighted_shell hk hd hs x r)⟩

theorem zero_components (hk : 0 ≤ κ) (hs : 5*tanh κ < 1) (hx : x ≠ 0) :
    HasSum (fun z : Source x => z.val.weight κ 0) (C 0 (cubicK κ) x 0) :=
  susceptibility_expansion hk hx (susceptibility_bound hk hs).1

theorem zero_decay (hk : 0 ≤ κ) (hd : 0 < d) (hs : 5*tanh κ * exp d < 1) :
    Bulk.Decay (d/2) (1 + 6 * Suscept.tail κ (exp d)) (corr κ 0) := by
  have hT : 0 ≤ Suscept.tail κ (exp d) :=
    div_nonneg (mul_nonneg (Suscept.tanh_nn hk) (exp_pos _).le) (sub_nonneg.mpr hs.le)
  refine ⟨half_pos hd,by positivity,?_⟩
  intro t u
  refine ⟨(physical_bound hk le_rfl t u).1,?_⟩
  have hA (A : Finset Cubic) : 0 ≤ bulk 0 (cubicK κ) A :=
    ge_of_tendsto (limit _ _ le_rfl (cubic_pos hk) A) (Eventually.of_forall
      fun _ => local_nonneg _ _ le_rfl (cubic_pos hk) _ _)
  unfold corr C
  apply le_trans (sub_le_self _ (mul_nonneg (hA _) (hA _)))
  have hq := Suscept.limit_bound hk hd.le hs {point t u}
  rw [sum_singleton,Suscept.tilt,mul_comm] at hq
  have hl : Bulk.size u ≤ (taxicab (point t u):ℝ) := by
    simp [Bulk.size,taxicab,point]
  rw [Bulk.envelope,show 2 * (d/2) = d by ring,neg_mul,exp_neg,← div_eq_mul_inv,
    le_div_iff₀ (exp_pos _)]
  exact le_trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl hd.le)) (hA _)) hq

end FieldParity.Local
#print axioms FieldParity.Local.zero_components
#print axioms FieldParity.Local.zero_remainder
#print axioms FieldParity.Local.zero_decay
