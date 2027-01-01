import LocalShell
noncomputable section
namespace FieldParity.Local
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open WindingBand SpinOverlap
open scoped Classical
variable {κ h : ℝ} {x : Cubic}

theorem shell_card (r : ℕ) : (shell r).card = 24*(r+1)^2 + 2 := by
  have hs : cube r ⊆ cube (r+1) := by
    intro y hy
    rw [cube_mem] at hy ⊢
    omega
  rw [shell,card_sdiff_of_subset hs,cube_card,cube_card]
  exact Nat.sub_eq_of_eq_add (by ring)

/-- The product sum only has to get arbitrarily small. -/
theorem contact_criterion (hk : 0 ≤ κ) (hh : 0 ≤ h) (hx : x ≠ 0)
    (hr : ∀ ε : ℝ, 0 < ε → ∃ r, ∑ y ∈ shell r, contact κ h x y < ε) :
    HasSum (fun z : Source x => z.val.weight κ h) (C h (cubicK κ) x 0) := by
  rw [HasSum,Metric.tendsto_nhds]
  intro ε he
  obtain ⟨r,hR⟩ := hr ε he
  let e : BoundedSource x r → Source x := Subtype.val
  filter_upwards [eventually_ge_atTop (univ.image e)] with S hS
  rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (source_upper hk hh hx S))]
  have hle : partialMass κ h x r ≤ ∑ z ∈ S, z.val.weight κ h := by
    have hu := sum_le_sum_of_subset_of_nonneg (f:=fun z : Source x => z.val.weight κ h)
      (show univ.image e ⊆ S from hS) (fun z _ _ => z.val.pos_weight hk hh)
    rw [sum_image (show Function.Injective e from Subtype.val_injective).injOn] at hu
    exact hu
  exact lt_of_le_of_lt ((sub_le_sub_left hle _).trans (shell_bound hk hh hx r)) hR

/-- In dimension three a uniform o(1/r) upper bound on each two-point
function on shells is sufficient. This does not establish that decay. -/
theorem subinverse (hk : 0 ≤ κ) (hx : x ≠ 0) (f : ℕ → ℝ)
    (hl : Tendsto (fun r : ℕ => ((r:ℝ)+1)*f r) atTop (𝓝 0))
    (hf : ∀ᶠ r in atTop, ∀ y ∈ shell r, two κ 0 y ≤ f r ∧
       bulk 0 (cubicK κ) (pair y x) ≤ f r) :
    HasSum (fun z : Source x => z.val.weight κ 0) (C 0 (cubicK κ) x 0) := by
  apply contact_criterion hk le_rfl hx
  intro ε he
  have ht := (hl.pow 2).const_mul 26
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at ht
  obtain ⟨r,hf',hr⟩ := (hf.and (ht.eventually (gt_mem_nhds he))).exists
  refine ⟨r,lt_of_le_of_lt ?_ hr⟩
  calc
    _ ≤ ∑ _ ∈ shell r, f r ^ 2 := by
      apply sum_le_sum
      intro y hy
      obtain ⟨ha,hb⟩ := hf' y hy
      rw [sq]
      exact mul_le_mul hb ha (two_nonneg hk le_rfl y) ((two_nonneg hk le_rfl y).trans ha)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,shell_card]
      push_cast
      rw [mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) r]) (sq_nonneg _)

end FieldParity.Local
#print axioms FieldParity.Local.shell_card
#print axioms FieldParity.Local.contact_criterion
#print axioms FieldParity.Local.subinverse
