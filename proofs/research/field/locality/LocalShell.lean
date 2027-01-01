import LocalZero
import GlueSwitch
noncomputable section
namespace FieldParity.Local
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open WindingBand SpinOverlap
open scoped Classical
variable {κ h : ℝ} {x : Cubic}

def shell (r : ℕ) := cube (r+1) \ cube r

def contact (κ h : ℝ) (x y : Cubic) :=
  bulk h (cubicK κ) (pair y x) * two κ h y

theorem bulk_pair {Λ : Finset Cubic} (w v : Λ) :
    avg (boxNet h (cubicK κ) Λ) (pair v w) ≤ bulk h (cubicK κ) (pair v.val w.val) := by
  have hu : pair v.val w.val ⊆ Λ := by
    unfold pair
    split
    · exact empty_subset _
    exact insert_subset v.property (singleton_subset_iff.mpr w.property)
  have he : (pair v.val w.val).subtype (· ∈ Λ) = pair v w := by
    ext j
    rw [mem_subtype]
    unfold pair
    simp only [Subtype.ext_iff]
    split <;> simp only [notMem_empty,mem_insert,mem_singleton,Subtype.ext_iff]
  have hq := le_ciSup (box_bdd h (cubicK κ) (pair v.val w.val)) Λ
  rwa [momentAt,ite_eq_left hu,he] at hq

theorem shell_hit (hk : 0 ≤ κ) (hh : 0 ≤ h)
    {Λ : Finset Cubic} (hy : (0:Cubic) ∈ Λ) {M : Finset Λ}
    (hu : (⟨0,hy⟩ : Λ) ∈ M) (r : ℕ) :
    ConeMass.Chart.mass (boxNet h (cubicK κ) Λ) M
      (fun z => ¬ z.1.image Subtype.val ⊆ cube r) ≤
    ConeMass.Chart.mass (boxNet h (cubicK κ) Λ) M
      (fun z => ∃ y ∈ univ.filter (fun v : Λ => v.val ∈ shell r), y ∈ z.1) := by
  let G := boxNet h (cubicK κ) Λ
  let u : Λ := ⟨0,hy⟩
  have hs : Height G (fun i => radius i.val) := by
    intro e he
    change radius e.1.val ≤ radius e.2.val + 1 ∧ radius e.2.val ≤ radius e.1.val + 1
    have := radius_step (κ:=κ) e.1.val e.2.val he
    omega
  rw [ConeMass.disintegrate G hu,ConeMass.disintegrate G hu]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [sum_filter,sum_filter]
  apply sum_le_sum
  intro z _
  have hm := mass_nonneg G (fun i => cubic_pos hk _ _) (fun _ => hh) z
  by_cases hzero : mass G z = 0
  · simp [hzero]
  split
  · rename_i hi
    obtain ⟨he,ho⟩ := hi
    obtain ⟨v,hv,hc⟩ := not_subset.mp ho
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    have hn : w ∈ block G z u := hw
    obtain ⟨_,p⟩ := (rep_eq G z u w).mp ((mem_block _ _ _ _).mp hn).symm
    rw [cube_mem] at hc
    have hu' : radius u.val = 0 := by simp [u,radius]
    obtain ⟨y,hy',hr⟩ := crosses G z hzero hs p ((r:ℤ)+1) (Or.inl ⟨by omega,by omega⟩)
    have hmem : y.val ∈ shell r := by
      rw [shell,Finset.mem_sdiff,cube_mem,cube_mem]
      omega
    exact le_of_eq (ite_eq_left ⟨he,y,mem_filter.mpr ⟨mem_univ _,hmem⟩,
      (mem_block G z u y).mpr hy'⟩).symm
  · split
    · exact hm
    · exact le_rfl


theorem contact_nonneg (hk : 0 ≤ κ) (hh : 0 ≤ h) (x y : Cubic) : 0 ≤ contact κ h x y :=
  mul_nonneg (ge_of_tendsto (limit _ _ hh (cubic_pos hk) _) (Eventually.of_forall
    fun Λ => local_nonneg h _ hh (cubic_pos hk) _ Λ)) (two_nonneg hk hh y)

theorem shell_bound (hk : 0 ≤ κ) (hh : 0 ≤ h) (hx : x ≠ 0) (r : ℕ) :
    C h (cubicK κ) x 0 - partialMass κ h x r ≤ ∑ y ∈ shell r, contact κ h x y := by
  apply le_of_tendsto ((limit_C _ _ hh (cubic_pos hk) x 0).sub (partial_limit hk hh x r))
  filter_upwards [eventually_ge_atTop (cube r),eventually_ge_atTop ({x,0}:Finset Cubic)]
    with Λ hL hxy
  have ha : x ∈ Λ := hxy (by simp)
  have hb : (0:Cubic) ∈ Λ := hxy (by simp)
  let G := boxNet h (cubicK κ) Λ
  let a : Λ := ⟨x,ha⟩
  let b : Λ := ⟨0,hb⟩
  let S := univ.filter (fun y : Λ => y.val ∈ shell r)
  have hm : a ≠ b := fun he => hx (congrArg Subtype.val he)
  have hg : ∀ i, 0 ≤ G.K i := fun i => cubic_pos hk _ _
  rw [finite_exhaustion ha hb hx hL]
  apply (shell_hit hk hh hb (by simp) r).trans
  apply (marked_union G hg {a,b} S _ (fun _ h' => h')).trans
  have hs : S.image Subtype.val ⊆ shell r := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hv).2
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun y _ _ => contact_nonneg hk hh x y))
  rw [sum_image Subtype.val_injective.injOn]
  apply sum_le_sum
  intro v _
  apply (switch_product G hg (fun _ => hh) hm v).trans
  exact mul_le_mul (bulk_pair a v) (finite_below_bulk hb v)
    (gks₁ G hg (fun _ => hh) _) (le_trans (gks₁ G hg (fun _ => hh) _) (bulk_pair a v))

theorem shell_summable (hk : 0 ≤ κ) (hh : 0 ≤ h) (hs : Summable (two κ h)) (x : Cubic) (r : ℕ) :
    ∑ y ∈ shell r, contact κ h x y ≤ (∑' y, two κ h y) - ∑ y ∈ cube r, two κ h y := by
  have hd : Disjoint (shell r) (cube r) :=
    disjoint_left.mpr (fun _ hy => (Finset.mem_sdiff.mp hy).2)
  have hu := hs.sum_le_tsum (shell r ∪ cube r) (fun i _ => two_nonneg hk hh i)
  rw [sum_union hd] at hu
  apply le_trans _ (le_sub_iff_add_le.mpr hu)
  exact sum_le_sum fun y _ => mul_le_of_le_one_left (two_nonneg hk hh y) (moment_le _ _ _)

theorem susceptibility_expansion (hk : 0 ≤ κ) (hx : x ≠ 0) (hs : Summable (two κ 0)) :
    HasSum (fun z : Source x => z.val.weight κ 0) (C 0 (cubicK κ) x 0) :=
  summable_components hk le_rfl hx hs fun r =>
    (shell_bound hk le_rfl hx r).trans (shell_summable hk le_rfl hs x r)

end FieldParity.Local
#print axioms FieldParity.Local.bulk_pair
#print axioms FieldParity.Local.shell_hit
#print axioms FieldParity.Local.shell_bound
#print axioms FieldParity.Local.susceptibility_expansion
