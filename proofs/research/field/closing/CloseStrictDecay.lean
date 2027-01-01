import CloseStrictRate

/-! Reflection symmetry at zero field, then a pointwise estimate with
unit prefactor from the supermultiplicative directional rate. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open WindingBand SpinOverlap
open scoped Classical
variable {κ : ℝ} {r : ℕ}

theorem singleton_vanishes (hk : 0 ≤ κ) (x : Cubic) :
    bulk 0 (cubicK κ) {x} = 0 := by
  have ht := limit 0 (cubicK κ) le_rfl (cubic_pos hk) {x}
  apply le_antisymm _ (ge_of_tendsto ht (Eventually.of_forall
    (fun Λ => local_nonneg _ _ le_rfl (cubic_pos hk) {x} Λ)))
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop ({x}:Finset Cubic)] with Λ hΛ
  have hx : x ∈ Λ := singleton_subset_iff.mp hΛ
  let a : Λ := ⟨x,hx⟩
  have he : ({x} : Finset Cubic).subtype (· ∈ Λ) = {a} := by
    ext u
    simp [a,Subtype.ext_iff]
  rw [momentAt,ite_eq_left (show ({x}:Finset Cubic) ⊆ Λ from hΛ),he]
  have hw := wick (boxNet 0 (cubicK κ) Λ) (fun i => cubic_pos hk i.1.val i.2.val)
    (fun _ => rfl) (mem_singleton_self a)
  simpa using hw

theorem test_exponential (hk : 0 < κ) (hf : passes κ r) (x : Cubic) :
    C 0 (cubicK κ) x 0 ≤ exp (-(radius x:ℝ) / (r+1:ℝ)) := by
  apply (upper_from_rate hk le_rfl x).trans
  rw [neg_div]
  exact exp_le_exp.mpr (neg_le_neg (test_lower hk hf x))

theorem pair_exponential (hk : 0 < κ) (hf : passes κ r) (y x : Cubic) :
    bulk 0 (cubicK κ) (pair y x) ≤ exp (-(radius (y-x):ℝ) / (r+1:ℝ)) := by
  have ht := test_exponential hk hf (y-x)
  rw [←bulk_displace κ 0 (y-x) x,sub_add_cancel,C,singleton_vanishes hk.le,
    zero_mul,sub_zero] at ht
  exact ht

theorem test_decay (hk : 0 < κ) (hf : passes κ r) :
    Bulk.Decay (1 / (4 * (r+1:ℝ))) 1 (corr κ 0) := by
  refine ⟨by positivity,zero_le_one,?_⟩
  intro t u
  refine ⟨(physical_bound hk.le le_rfl t u).1,(test_exponential hk hf (point t u)).trans ?_⟩
  have hs : Bulk.size u ≤ 2 * (radius (point t u):ℝ) := by
    have he : |u.1| + |u.2| ≤ 2 * radius (point t u) := by
      change |u.1| + |u.2| ≤ 2 * max |(t:ℤ)| (max |u.1| |u.2|)
      omega
    unfold Bulk.size
    exact_mod_cast he
  rw [Bulk.envelope,one_mul,exp_le_exp]
  have hn : (0:ℝ) < r+1 := by positivity
  field_simp
  linarith

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.singleton_vanishes
#print axioms FieldParity.Local.Zero.test_exponential
#print axioms FieldParity.Local.Zero.pair_exponential
#print axioms FieldParity.Local.Zero.test_decay
