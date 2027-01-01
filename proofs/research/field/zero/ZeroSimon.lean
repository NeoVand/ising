import ZeroBoundary
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

variable [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
variable {x : V} {U T : Finset V} {S : Finset E}

theorem propagate (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, G.h v = 0)
    (hx : x ∉ U) (hb : ∀ i ∉ S, G.K i ≠ 0 → G.src i ∈ U ∧ G.dst i ∈ U)
    (R : Finset E) (ht : T ⊆ U) :
    spinSum (onSet G (R ∪ S)) (flip x T) ≤
    ∑ y ∈ U, avg (onSet G S) (pair x y) * spinSum (onSet G (R ∪ S)) (flip y T) := by
  induction R using Finset.induction_on generalizing T with
  | empty =>
    rw [empty_union]
    exact wick_sum _ (onK G hk _) hh x hx ht
  | @insert i R hi ih =>
    rw [insert_union]
    by_cases hs : i ∈ S
    · rw [insert_eq_of_mem (mem_union_right _ hs)]
      exact ih ht
    have hn : i ∉ R ∪ S := by simp [hi,hs]
    simp only [restore_flip G hn]
    by_cases hz : G.K i = 0
    · simpa [hz] using ih ht
    obtain ⟨hu,hv⟩ := hb _ hs hz
    have h₁ := mul_le_mul_of_nonneg_left (ih ht) (cosh_pos (G.K i)).le
    have h₂ := mul_le_mul_of_nonneg_left (ih (flip_sub hu (flip_sub hv ht)))
      (sinh_nonneg_iff.mpr (hk i))
    apply (add_le_add h₁ h₂).trans_eq
    rw [mul_sum,mul_sum,←sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)

/-- Separator inequality derived by restoring exterior bonds in the Wick bound.
No random-cluster comparison or sharpness input is needed here. -/
theorem simon (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, G.h v = 0)
    (hx : x ∉ U) (hb : ∀ i ∉ S, G.K i ≠ 0 → G.src i ∈ U ∧ G.dst i ∈ U)
    {z : V} (hz : z ∈ U) :
    avg G (pair x z) ≤ ∑ y ∈ U, avg (onSet G S) (pair x y) * avg G (pair y z) := by
  have ht := propagate G hk hh hx hb univ (singleton_subset_iff.mpr hz)
  have he (u : V) : flip u {z} = pair u z := by
    by_cases hu : u = z <;> simp [flip,pair,hu]
  simp only [union_eq_left.mpr (subset_univ S),all_on,he] at ht
  simpa only [avg,sum_div,mul_div_assoc] using div_le_div_of_nonneg_right ht G.Z_pos.le

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.propagate
#print axioms FieldParity.Local.Zero.simon
