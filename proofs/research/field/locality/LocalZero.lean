import LocalHamiltonian
noncomputable section
namespace FieldParity.Local
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open WindingBand SpinOverlap
open scoped Classical

variable {κ h : ℝ} {x : Cubic}

/-- The finite union estimate for contacts of the marked component. -/
theorem marked_union {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) (hk : ∀ e, 0 ≤ G.K e) (M S : Finset V)
    (P : ConeMass.Mark V E → Prop) (hu : ∀ z, P z → ∃ i ∈ S, i ∈ z.1) :
    ConeMass.Chart.mass G M P ≤ ∑ i ∈ S, ConeMass.Chart.mass G M (fun z => i ∈ z.1) := by
  simp only [ConeMass.Chart.mass,sum_filter]
  rw [sum_comm (s:=S)]
  apply sum_le_sum
  intro z _
  have hz := ConeMass.weight_nonneg G hk z
  have ht (i : V) (_ : i ∈ S) :
      0 ≤ if ConeMass.Valid G M z ∧ i ∈ z.1 then ConeMass.weight G z else 0 := by
    split <;> simp [hz]
  split_ifs with he
  · obtain ⟨i,hi,hv⟩ := hu z he.2
    simpa only [ite_eq_left (show ConeMass.Valid G M z ∧ i ∈ z.1 from ⟨he.1,hv⟩)] using
      single_le_sum ht hi
  · exact sum_nonneg ht

def two (κ h : ℝ) (y : Cubic) := bulk h (cubicK κ) (pair y 0)

theorem two_nonneg (hk : 0 ≤ κ) (hh : 0 ≤ h) (y : Cubic) : 0 ≤ two κ h y :=
  ge_of_tendsto (limit _ _ hh (cubic_pos hk) _) (Eventually.of_forall
    fun Λ => local_nonneg h _ hh (cubic_pos hk) _ Λ)

theorem finite_below_bulk
    {Λ : Finset Cubic} (hy : (0:Cubic) ∈ Λ) (v : Λ) :
    avg (boxNet h (cubicK κ) Λ) (pair v ⟨0,hy⟩) ≤ two κ h v.val := by
  have hu : pair v.val 0 ⊆ Λ := by
    unfold pair
    split
    · exact empty_subset _
    exact insert_subset v.property (singleton_subset_iff.mpr hy)
  have he : (pair v.val 0).subtype (· ∈ Λ) = pair v (⟨0,hy⟩ : Λ) := by
    ext w
    rw [mem_subtype]
    have hv : v = (⟨0,hy⟩ : Λ) ↔ v.val = 0 := Subtype.ext_iff
    unfold pair
    simp only [hv]
    split
    · simp
    simp only [mem_insert,mem_singleton,Subtype.ext_iff]
  have hq : momentAt h (cubicK κ) (pair v.val 0) Λ ≤ two κ h v.val :=
    le_ciSup (box_bdd _ _ _) Λ
  rwa [momentAt,ite_eq_left hu,he] at hq

theorem sum_tail (hk : 0 ≤ κ) (hh : 0 ≤ h) (hs : Summable (two κ h))
    (r : ℕ) (Λ : Finset Cubic) :
    (∑ v : Λ with v.val ∉ cube r, two κ h v.val) ≤
    (∑' y, two κ h y) - ∑ y ∈ cube r, two κ h y := by
  let S := univ.filter fun v : Λ => v.val ∉ cube r
  have hd : Disjoint (S.image Subtype.val) (cube r) := by
    apply disjoint_left.mpr
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hv).2
  have hu := hs.sum_le_tsum (S.image Subtype.val ∪ cube r) (fun i _ => two_nonneg hk hh i)
  rw [sum_union hd, sum_image Subtype.val_injective.injOn] at hu
  exact le_sub_iff_add_le.mpr hu

theorem cube_exhausts : Tendsto cube atTop atTop := by
  rw [tendsto_atTop]
  intro S
  let f := fun v => (radius v).natAbs
  filter_upwards [eventually_ge_atTop (S.sup f)] with n hn
  intro y hy
  rw [cube_mem]
  have ht : (radius y).natAbs ≤ n := (le_sup (f:=f) hy).trans hn
  omega


theorem summable_components (hk : 0 ≤ κ) (hh : 0 ≤ h) (hx : x ≠ 0)
    (hs : Summable (two κ h))
    (hr : ∀ r, C h (cubicK κ) x 0 - partialMass κ h x r ≤
      (∑' y, two κ h y) - ∑ y ∈ cube r, two κ h y) :
    HasSum (fun z : Source x => z.val.weight κ h) (C h (cubicK κ) x 0) := by
  rw [HasSum,Metric.tendsto_nhds]
  intro ε he
  have ht := hs.hasSum.comp cube_exhausts
  have ht' : Tendsto (fun n => (∑' y, two κ h y) - ∑ y ∈ cube n, two κ h y) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,sub_self] using ht.const_sub (∑' y, two κ h y)
  obtain ⟨r,hR⟩ := (ht'.eventually (gt_mem_nhds he)).exists
  let e : BoundedSource x r → Source x := Subtype.val
  filter_upwards [eventually_ge_atTop (univ.image e)] with S hS
  rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (source_upper hk hh hx S))]
  have hle : partialMass κ h x r ≤ ∑ z ∈ S, z.val.weight κ h := by
    have hu := sum_le_sum_of_subset_of_nonneg (f:=fun z : Source x => z.val.weight κ h)
      (show univ.image e ⊆ S from hS) (fun z _ _ => z.val.pos_weight hk hh)
    rw [sum_image (show Function.Injective e from Subtype.val_injective).injOn] at hu
    exact hu
  exact lt_of_le_of_lt ((sub_le_sub_left hle _).trans (hr r)) hR

end FieldParity.Local
#print axioms FieldParity.Local.marked_union
#print axioms FieldParity.Local.finite_below_bulk
#print axioms FieldParity.Local.sum_tail
#print axioms FieldParity.Local.cube_exhausts
#print axioms FieldParity.Local.summable_components
