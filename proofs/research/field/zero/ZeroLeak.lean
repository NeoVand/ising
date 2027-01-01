import ZeroChart
import ZeroIterate
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open FieldGlue.Close
variable [Fintype V] [Fintype E] [DecidableEq E]
variable {G : Graph V E} {κ : ℝ} {r : ℕ} {B : Net V} {x : V}

theorem chart_row (hk : 0 ≤ κ) (hh : ∀ v, G.h v = 0) (hg : Growth G B)
    (P : Chart G κ B r x) :
    ∑ y ∈ B (r+1) x \ B r x, kernel G B (r+1) x y ≤ ∑ z ∈ shell r, test κ r z := by
  let S := B (r+1) x \ B r x
  let A := univ.filter (fun y : B (r+1) x => y.val ∉ B r x)
  let i : B (r+1) x := ⟨x,(hg.chart _).self x⟩
  have hs : A.image Subtype.val = S := by
    ext y
    simp [A,S,and_comm]
  have hu : A.image P.site ⊆ shell r := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact P.shell v (mem_filter.mp hv).2
  change (∑ y ∈ S, kernel G B (r+1) x y) ≤ _
  rw [← hs,sum_image Subtype.val_injective.injOn]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hu (fun z _ _ => local_nonneg _ _ le_rfl (cubic_pos hk) _ _))
  rw [sum_image P.site.injective.injOn]
  apply sum_le_sum
  intro v _
  exact (inner_avg P.iso hh i v).trans_le (to_cube hk P.site P.coords i v (P.origin _ rfl))

omit [DecidableEq E] in
theorem crosses_region (hg : Growth G B) (x : V) (r : ℕ)
    (j : E) (hj : j ∉ region (G:=G) B (r+1) x) (hk : G.K j ≠ 0) :
    G.src j ∈ univ \ B r x ∧ G.dst j ∈ univ \ B r x := by
  have hn (hs : G.src j ∈ B (r+1) x) (ht : G.dst j ∈ B (r+1) x) : False :=
    hj (mem_filter.mpr ⟨mem_univ _,hk,⟨⟨_,hs⟩,rfl⟩,⟨⟨_,ht⟩,rfl⟩⟩)
  have hl : Link G (G.src j) (G.dst j) := ⟨j,hk,Or.inl ⟨rfl,rfl⟩⟩
  exact ⟨mem_sdiff.mpr ⟨mem_univ _,fun h =>
    hn (hg.nested _ _ _ r.le_succ h) ((hg.chart r).step _ _ _ h hl).1⟩,
    mem_sdiff.mpr ⟨mem_univ _,fun h =>
    hn ((hg.chart r).step _ _ _ h (link_rev G hl)).1 (hg.nested _ _ _ r.le_succ h)⟩⟩

theorem weighted_contract (hk : 0 ≤ κ) (hh : ∀ v, G.h v = 0) (hK : ∀ i, 0 ≤ G.K i)
    (hg : Growth G B) (P : ∀ x, Nonempty (Chart G κ B r x))
    {b : ℝ} (ht : (∑ z ∈ shell r, test κ r z) ≤ exp (-b * (↑r+1))) :
    ∀ x, ∃ w : V → ℝ, (∀ y, 0 ≤ w y) ∧
    (∑ y ∈ B (r+1) x, w y) ≤ exp (-b * (↑r+1)) ∧
    ∀ z ∉ B (r+1) x, avg G (pair x z) ≤ ∑ y ∈ B (r+1) x, w y * avg G (pair y z) := by
  intro x
  let F := kernel G B (r+1) x
  refine ⟨fun y => if y ∉ B r x then F y else 0,fun y =>
    ite_nonneg (gks₁ _ (onK G hK _) (fun v => (hh v).ge) _) le_rfl,?_,?_⟩
  · rw [←sum_filter,←sdiff_eq_filter]
    exact (chart_row hk hh hg (P x).some).trans ht
  intro z hz
  have hs : x ∉ univ \ B r x := fun h => (mem_sdiff.mp h).2 ((hg.chart r).self x)
  have hy : z ∈ univ \ B r x := mem_sdiff.mpr
    ⟨mem_univ _,fun h => hz (hg.nested _ _ _ r.le_succ h)⟩
  apply (simon G hK hh hs (crosses_region hg x r) hy).trans_eq
  let g := fun y => (if y ∉ B r x then F y else 0) * avg G (pair y z)
  have he : (∑ y ∈ univ \ B r x, F y * avg G (pair y z)) = ∑ y, g y := by
    rw [sdiff_eq_filter,sum_filter]
    exact sum_congr rfl fun y _ => by by_cases h : y ∈ B r x <;> simp [g,h]
  apply he.trans
  symm
  apply sum_subset (subset_univ _)
  intro y _ hy
  have hzero : F y = 0 := missed hh ((hg.chart _).self _) y hy
  simp [hzero]

theorem shell_contract (hk : 0 ≤ κ) (hh : ∀ v, G.h v = 0) (hK : ∀ i, 0 ≤ G.K i)
    (hg : Growth G B) (P : ∀ x, Nonempty (Chart G κ B r x))
    (ht : passes κ r) : contraction G B (r+1) := by
  have he : -(1:ℝ) / (↑r + 1) * (↑r + 1) = -1 := div_mul_cancel₀ _ (by positivity)
  simpa only [contraction,←neg_div,he] using
    weighted_contract hk hh hK hg P (b:=1/((r:ℝ)+1)) (by rw [neg_mul,div_mul_cancel₀ _ (by positivity)]; exact ht)

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.chart_row
#print axioms FieldParity.Local.Zero.crosses_region
#print axioms FieldParity.Local.Zero.weighted_contract
#print axioms FieldParity.Local.Zero.shell_contract
