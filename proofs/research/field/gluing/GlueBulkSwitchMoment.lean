import GlueBulkSwitch

/-! Summing visits in the other order gives the first moment of the
source component. More generally a nonnegative site function may be
summed over the cluster whenever the weighted contact sum is finite. -/
noncomputable section
namespace FieldParity.Local
open Finset IsingWind.Flat
open scoped Classical
variable {κ : ℝ} {x : Cubic}

theorem switch_tonelli {A B : Type} {f : A × B → ℝ} {g : A → ℝ} {h : B → ℝ}
    (hp : 0 ≤ f) (hs : Summable g)
    (hu : ∀ a, HasSum (fun b => f (a,b)) (g a))
    (hv : ∀ b, HasSum (fun a => f (a,b)) (h b)) :
    HasSum h (∑' a, g a) := by
  have hsum : Summable f :=
    (summable_prod_of_nonneg hp).mpr ⟨fun y => (hu y).summable,
      hs.congr (fun y => (hu y).tsum_eq.symm)⟩
  have hf : HasSum f (∑' a, g a) := by
    rw [(hsum.hasSum.prod_fiberwise hu).tsum_eq]
    exact hsum.hasSum
  have hflip : HasSum (fun i : B × A => f (i.2,i.1))
      (∑' a, g a) := (Equiv.prodComm B A).hasSum_iff.mpr hf
  exact hflip.prod_fiberwise hv

theorem bulk_weighted_visits (hk : 0 ≤ κ) (hx : x ≠ 0)
    (hs : HasSum (fun z : Source x => z.val.weight κ 0) (C 0 (cubicK κ) x 0))
    (q : Cubic → ℝ) (hq : ∀ y, 0 ≤ q y)
    (ht : Summable (fun y => q y * contact κ 0 x y)) :
    HasSum (fun z : Source x => (∑ y ∈ z.val.sites, q y) * z.val.weight κ 0)
      (∑' y, q y * contact κ 0 x y) := by
  let f : Cubic × Source x → ℝ := fun i =>
    q i.1 * (if i.1 ∈ i.2.val.sites then i.2.val.weight κ 0 else 0)
  have hp : 0 ≤ f := by
    intro i
    exact mul_nonneg (hq _) (ite_nonneg (i.2.val.pos_weight hk le_rfl) le_rfl)
  have hu (y) : HasSum (fun z => f (y,z)) (q y * contact κ 0 x y) :=
    (bulk_switch hk hx hs y).mul_left (q y)
  refine switch_tonelli hp ht hu ?_
  intro z
  have hr : (∑ y ∈ z.val.sites, q y) * z.val.weight κ 0 =
      ∑ y ∈ z.val.sites, f (y,z) := by
    rw [sum_mul]
    exact sum_congr rfl fun y hy => by simp [f,hy]
  rw [hr]
  exact hasSum_sum_of_ne_finset_zero (fun y hy => by simp [f,hy])

theorem bulk_contact_summable (hk : 0 ≤ κ) (hs : Summable (two κ 0)) (x : Cubic) :
    Summable (contact κ 0 x) :=
  .of_nonneg_of_le (contact_nonneg hk le_rfl x)
    (fun y => mul_le_of_le_one_left (two_nonneg hk le_rfl y) (moment_le _ _ _)) hs

theorem bulk_first_moment (hk : 0 ≤ κ) (hx : x ≠ 0) (hs : Summable (two κ 0)) :
    HasSum (fun z : Source x => (z.val.sites.card:ℝ) * z.val.weight κ 0)
      (∑' y, contact κ 0 x y) := by
  have hv := bulk_weighted_visits hk hx (susceptibility_expansion hk hx hs)
    (fun _ => 1) (fun _ => zero_le_one) (by simpa using bulk_contact_summable hk hs x)
  simpa using hv

theorem bulk_first_moment_le (hk : 0 ≤ κ) (hx : x ≠ 0) (hs : Summable (two κ 0)) :
    (∑' z : Source x, (z.val.sites.card:ℝ) * z.val.weight κ 0) ≤ ∑' y, two κ 0 y := by
  rw [(bulk_first_moment hk hx hs).tsum_eq]
  exact (bulk_contact_summable hk hs x).tsum_le_tsum
    (fun y => mul_le_of_le_one_left (two_nonneg hk le_rfl y) (moment_le _ _ _)) hs

end FieldParity.Local
#print axioms FieldParity.Local.switch_tonelli
#print axioms FieldParity.Local.bulk_weighted_visits
#print axioms FieldParity.Local.bulk_contact_summable
#print axioms FieldParity.Local.bulk_first_moment
#print axioms FieldParity.Local.bulk_first_moment_le

