import ZeroFree
import OpeningSusceptibility
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

variable {κ : ℝ} {r : ℕ}

theorem pass_of_finite (hk : 0 ≤ κ) (hs : Summable (two κ 0)) :
    ∀ᶠ r in atTop, passes κ r := by
  have ht := hs.hasSum.comp cube_exhausts
  have ht' : Tendsto (fun n => (∑' y, two κ 0 y) - ∑ y ∈ cube n, two κ 0 y) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,sub_self] using ht.const_sub (∑' y, two κ 0 y)
  filter_upwards [ht'.eventually (gt_mem_nhds (exp_pos (-1)))] with r hr
  have hd : Disjoint (shell r) (cube r) :=
    disjoint_left.mpr (fun _ hy => (mem_sdiff.mp hy).2)
  have hu := hs.sum_le_tsum (shell r ∪ cube r) (fun i _ => two_nonneg hk le_rfl i)
  rw [sum_union hd] at hu
  exact (sum_le_sum fun z _ => le_ciSup (box_bdd 0 (cubicK κ) (pair z 0)) (cube (r+1))).trans
    ((le_sub_iff_add_le.mpr hu).trans hr.le)

theorem susceptibility (hk : 0 ≤ κ) (hf : passes κ r) :
    Summable (two κ 0) ∧ ∑' y, two κ 0 y ≤ budget (r+1) := by
  have hb (s : Finset Cubic) : ∑ y ∈ s, two κ 0 y ≤ budget (r+1) := by
    have ht := tendsto_finsetSum (s:=s) (fun y _ =>
      limit 0 (cubicK κ) le_rfl (cubic_pos hk) (pair y 0))
    apply le_of_tendsto ht
    filter_upwards [eventually_ge_atTop (insert (0:Cubic) s)] with Λ hL
    obtain ⟨h0,hS⟩ := insert_subset_iff.mp hL
    apply le_trans _ (finite_row hk hf h0)
    exact sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ =>
      local_nonneg _ _ le_rfl (cubic_pos hk) _ Λ)
  have hs := summable_of_sum_le (two_nonneg hk le_rfl) hb
  exact ⟨hs,hs.tsum_le_of_sum_le hb⟩

/-- One finite free-boundary test is both necessary and sufficient.
It succeeds eventually whenever it succeeds at any radius. -/
theorem criterion (hk : 0 ≤ κ) : Summable (two κ 0) ↔ ∃ r, passes κ r :=
  ⟨fun hs => (pass_of_finite hk hs).exists,fun ⟨_,hf⟩ => (susceptibility hk hf).1⟩

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.pass_of_finite
#print axioms FieldParity.Local.Zero.susceptibility
#print axioms FieldParity.Local.Zero.criterion
