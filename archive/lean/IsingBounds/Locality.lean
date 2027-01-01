import IsingBounds.LocalRecurrence

/-!
# An order-k fugacity coefficient is local to radius k-1

A new lattice shell is needed only when the order drops, since the
correction in the single-site identity is multiplied by X.
-/

noncomputable section
open Finset PowerSeries
namespace IsingBounds.Local

def neighbors (x : Site) : Finset Site :=
  univ.image (fun i => x + step i) ∪ univ.image (fun i => x - step i)

def grow (T : Finset Site) : Finset Site :=
  T ∪ T.biUnion neighbors

def reach : ℕ → Finset Site → Finset Site
  | 0, T => T
  | k+1, T => reach k (grow T)

/-- The order-zero coefficient sees only the empty configuration. -/
def scope : ℕ → Finset Site → Finset Site
  | 0, _ => ∅
  | k+1, T => reach k T

theorem subset_grow (T : Finset Site) : T ⊆ grow T := subset_union_left

theorem grow_mono {T U : Finset Site} (h : T ⊆ U) : grow T ⊆ grow U := by
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · exact mem_union_left _ (h hx)
  · obtain ⟨y, hy, hxy⟩ := mem_biUnion.mp hx
    exact mem_union_right _ (mem_biUnion.mpr ⟨y, h hy, hxy⟩)

theorem subset_reach (k : ℕ) (T : Finset Site) : T ⊆ reach k T := by
  induction k generalizing T with
  | zero => exact Subset.rfl
  | succ k ih => exact Subset.trans (subset_grow T) (ih (grow T))

theorem reach_mono (k : ℕ) {T U : Finset Site} (h : T ⊆ U) : reach k T ⊆ reach k U := by
  induction k generalizing T U with
  | zero => exact h
  | succ k ih => exact ih (grow_mono h)

theorem scope_grow (k : ℕ) (T : Finset Site) : scope k (grow T) ⊆ reach k T := by
  cases k with
  | zero => exact empty_subset _
  | succ k => exact Subset.rfl

private theorem coordinate_step (i j : Fin 3) : (step j i).natAbs ≤ 1 := by
  by_cases h : i = j
  · subst i; simp [step]
  · simp [step, Pi.single_eq_of_ne h]

private theorem grow_bound {T : Finset Site} {r : ℕ}
    (hT : ∀ x ∈ T, ∀ i, (x i).natAbs ≤ r) :
    ∀ x ∈ grow T, ∀ i, (x i).natAbs ≤ r+1 := by
  intro x hx i
  rcases mem_union.mp hx with hx | hx
  · exact Nat.le_succ_of_le (hT x hx i)
  obtain ⟨y, hy, hxy⟩ := mem_biUnion.mp hx
  have hb := hT y hy i
  rcases mem_union.mp hxy with hp | hm
  · obtain ⟨j, _, rfl⟩ := mem_image.mp hp
    have := coordinate_step i j
    rw [Pi.add_apply]
    omega
  · obtain ⟨j, _, rfl⟩ := mem_image.mp hm
    have := coordinate_step i j
    rw [Pi.sub_apply]
    omega

theorem reach_bound (k : ℕ) {T : Finset Site} {r : ℕ}
    (hT : ∀ x ∈ T, ∀ i, (x i).natAbs ≤ r) :
    ∀ x ∈ reach k T, ∀ i, (x i).natAbs ≤ r+k := by
  induction k generalizing T r with
  | zero => exact hT
  | succ k ih =>
    intro x hx i
    have h := ih (grow_bound hT) x hx i
    omega

/-- A chart on a coordinate cube of radius k-1 is sufficient at order k. -/
theorem scope_origin_bound {k : ℕ} {x : Site} (hx : x ∈ scope k {0}) (i : Fin 3) :
    (x i).natAbs ≤ k-1 := by
  cases k with
  | zero => simp [scope] at hx
  | succ k =>
    have h := reach_bound k (T := {0}) (r := 0) (by simp) x hx i
    omega

theorem supported_setUp {T : Finset Site} {x : Site} {F : Pattern → ℝ}
    (hF : Supported (insert x T) F) : Supported T (setUp x F) := by
  intro σ τ heq
  apply hF
  intro y hy
  by_cases hxy : y = x
  · subst y; simp
  · rw [Function.update_of_ne hxy, Function.update_of_ne hxy]
    exact heq y ((mem_insert.mp hy).resolve_left hxy)

theorem supported_correction {T : Finset Site} {x : Site} {F : Pattern → ℝ}
    (u : ℝ) (hx : x ∈ T) (hF : Supported T F) : Supported (grow T) (correction u x F) := by
  intro σ τ heq
  have hf (b : Bool) : F (Function.update σ x b) = F (Function.update τ x b) := by
    apply hF
    intro y hy
    by_cases hxy : y = x
    · subst y; simp
    · rw [Function.update_of_ne hxy, Function.update_of_ne hxy]
      exact heq y (subset_grow T hy)
  have hloc : ∀ y ∈ neighbors x, σ y = τ y :=
    fun y hy => heq y (mem_union_right _ (mem_biUnion.mpr ⟨x, hx, hy⟩))
  have hc : cost u x σ = cost u x τ := by
    apply prod_congr rfl
    intro i hi
    rw [hloc (x + step i) (mem_union_left _ (mem_image_of_mem _ hi)),
        hloc (x - step i) (mem_union_right _ (mem_image_of_mem _ hi))]
  unfold correction
  rw [heq x (subset_grow T hx), hc, hf, hf]

/-- Independent of the rest of the graph, including the number of sites.
The first argument of `scope` counts the power of the fugacity. -/
theorem coefficient_local (u : ℝ) (k : ℕ) :
    ∀ (T : Finset Site) (F : Pattern → ℝ), Supported T F →
      ∃ c : ℝ, ∀ (b : Box) (π : Site → Fin b.size), Chart u b π (scope k T) →
        PowerSeries.coeff k (b.expect (F ∘ observe π)) = c := by
  induction k with
  | zero =>
    intro T F _
    refine ⟨F (fun _ => false), ?_⟩
    intro b π _
    rw [coeff_zero_eq_constantCoeff]
    have heq : observe π ∅ = fun _ => false := by funext x; simp [observe]
    simp [Box.expect, heq]
  | succ k ih =>
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro F hF
      refine ⟨0, ?_⟩
      intro b π _
      have hconst : F ∘ observe π = fun _ => F (fun _ => false) := by
        funext S
        exact hF _ _ (by simp)
      rw [hconst, b.expect_const, PowerSeries.coeff_C]
      simp
    | @insert x T hx ihT =>
      intro F hF
      have hxin := mem_insert_self x T
      obtain ⟨c, hc⟩ := ihT (setUp x F) (supported_setUp hF)
      obtain ⟨d, hd⟩ := ih (grow (insert x T)) (correction u x F)
        (supported_correction u hxin hF)
      refine ⟨c + d, ?_⟩
      intro b π hchart
      rw [chart_split u b π _ x hxin F hF (hchart.restrict (subset_reach k _)),
        map_add, coeff_succ_X_mul, hc b π (hchart.restrict (reach_mono k (subset_insert x T))),
        hd b π (hchart.restrict (scope_grow k _))]

/-- One coefficient value works at every root with the required chart. -/
theorem spin_local (u : ℝ) (k : ℕ) :
    ∃ c : ℝ, ∀ (b : Box) (π : Site → Fin b.size), Chart u b π (scope k {0}) →
      PowerSeries.coeff k (b.expect (b.spin (π 0))) = c := by
  let F : Pattern → ℝ := fun σ => if σ 0 then 1 else 0
  have hF : Supported {0} F := fun σ τ h => by unfold F; rw [h 0 (mem_singleton_self _)]
  obtain ⟨c, hc⟩ := coefficient_local u k {0} F hF
  refine ⟨c, ?_⟩
  intro b π hπ
  have heq : b.spin (π 0) = F ∘ observe π := by
    funext S
    simp [Box.spin, F, observe]
  rw [heq]
  exact hc b π hπ

end IsingBounds.Local
