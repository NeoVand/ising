import LocalCubic
import ConeProduct

/-! Supermultiplicativity of the truncated correlation, with the
on-site variance retained. The three sites need not be distinct. -/
noncomputable section
namespace FieldParity.Local
open Finset IsingWind.Flat IsingCover Filter Topology
open scoped Classical
variable {U : Type} [DecidableEq U] {k : U → U → ℝ} {h : ℝ}

theorem variance_product {V E : Type} [Fintype V] [Fintype E] [d : DecidableEq V]
    (G : Graph V E) (hk : ∀ e, 0 ≤ G.K e) (x y z : V) :
    G.covariance x y * G.covariance y z ≤ G.covariance x z * (1 - G.mean y^2) := by
  rw [show d = fun u v => Classical.propDecidable (u = v) from Subsingleton.elim _ _]
  exact ConeMass.conditional G hk x y z

theorem weak_product {V E : Type} [Fintype V] [Fintype E] [d : DecidableEq V]
    (G : Graph V E) (hk : ∀ e, 0 ≤ G.K e) (x y z : V) :
    G.covariance x y * G.covariance y z ≤ G.covariance x z := by
  rw [show d = fun u v => Classical.propDecidable (u = v) from Subsingleton.elim _ _]
  exact ConeMass.supermul G hk x y z

theorem box_variance {Λ : Finset U} {y : U} (hy : y ∈ Λ) :
    CAt h k y y Λ = 1 - (boxNet h k Λ).mean ⟨y,hy⟩ ^ 2 := by
  let G := boxNet h k Λ
  have he : spinSum G ∅ = G.Z := by simp [spinSum,monomial,Graph.Z]
  have hr : momentAt h k (pair y y) Λ = 1 := by
    simp only [pair,ite_true,momentAt,empty_subset]
    change avg G ∅ = 1
    rw [avg,he,div_self G.Z_pos.ne']
  rw [CAt,hr,at_single _ _ hy,sq]

theorem bulk_three (hk : ∀ u v, 0 ≤ k u v) (hh : 0 ≤ h) (x y z : U) :
    C h k x y * C h k y z ≤
      C h k x z * C h k y y := by
  have hl := limit_C _ _ hh hk
  apply le_of_tendsto_of_tendsto ((hl x y).mul (hl y z)) ((hl x z).mul (hl y y))
  filter_upwards [eventually_ge_atTop ({x,y,z} : Finset U)] with Λ hL
  have hx : x ∈ Λ := hL (by simp)
  have hy : y ∈ Λ := hL (by simp)
  have hz : z ∈ Λ := hL (by simp)
  rw [box_variance hy,same_box _ _ hx hy,same_box _ _ hy hz,same_box _ _ hx hz]
  exact variance_product (boxNet h k Λ) (fun i => hk i.1.val i.2.val) ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩

theorem bulk_three_weak (hk : ∀ u v, 0 ≤ k u v) (hh : 0 ≤ h) (x y z : U) :
    C h k x y * C h k y z ≤ C h k x z := by
  have hl := limit_C _ _ hh hk
  apply le_of_tendsto_of_tendsto ((hl x y).mul (hl y z)) (hl x z)
  filter_upwards [eventually_ge_atTop ({x,y,z} : Finset U)] with Λ hL
  have hx : x ∈ Λ := hL (by simp)
  have hy : y ∈ Λ := hL (by simp)
  have hz : z ∈ Λ := hL (by simp)
  rw [same_box _ _ hx hy,same_box _ _ hy hz,same_box _ _ hx hz]
  exact weak_product (boxNet h k Λ) (fun i => hk i.1.val i.2.val) ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩

end FieldParity.Local
#print axioms FieldParity.Local.variance_product
#print axioms FieldParity.Local.weak_product
#print axioms FieldParity.Local.box_variance
#print axioms FieldParity.Local.bulk_three
#print axioms FieldParity.Local.bulk_three_weak

