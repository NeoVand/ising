import ZeroProduct
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

variable [Fintype V] [Fintype E] (G : Graph V E)
def exterior (h : V → ℝ) (D : Finset V) :=
  profile G (fun v => if v ∈ D then G.h v else h v)

theorem discount (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    (h : V → ℝ) (hu : ∀ v, G.h v ≤ h v) (D : Finset V) :
    ConeMass.tau (profile G h) D ≤
      ((exterior G h D).Z / (profile G h).Z) * ConeMass.tau G D := by
  let L := exterior G h D
  have hm : ConeMass.tau L D ≤ ConeMass.tau G D :=
    tau_decreases G hk hh _ (fun v => by split <;> simp [hu]) D
  have he : eraseSites L D = eraseSites (profile G h) D := by
    have hz : (fun v => if v ∈ D then (0:ℝ) else L.h v) =
        (fun v => if v ∈ D then (0:ℝ) else h v) := by
      funext v
      by_cases hv : v ∈ D <;> simp [L,exterior,profile,hv]
    rw [eraseSites,hz]
    rfl
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (div_pos L.Z_pos (profile G h).Z_pos).le)
  rw [erased_Z,erased_Z,he]
  have ht := L.Z_pos
  have hz := (profile G h).Z_pos
  change _ ≤ L.Z / _ * _
  exact le_of_eq (by field_simp)

theorem discount_product (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    (h : V → ℝ) (hu : ∀ v, G.h v ≤ h v) (D : Finset V) :
    (exterior G h D).Z / (profile G h).Z ≤ ∏ v ∈ D, cosh (G.h v)/cosh (h v) := by
  let L := exterior G h D
  have hp (v : V) : 0 ≤ L.h v := by
    simp only [L,exterior,profile]
    split
    · exact hh v
    exact (hh v).trans (hu v)
  have hv (v : V) : L.h v ≤ h v := by
    simp only [L,exterior,profile]
    split <;> simp [hu]
  rw [div_le_iff₀ (profile G h).Z_pos]
  apply (independent_ratio L hk hp h hv).trans_eq
  congr 1
  rw [←prod_subset (subset_univ D) (f:=fun v => cosh (L.h v) / cosh (h v))
    (fun i _ hi => by simp [L,exterior,profile,hi,(cosh_pos _).ne'])]
  exact prod_congr rfl fun v hv => by simp [L,exterior,profile,hv]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.discount
#print axioms FieldParity.Local.Zero.discount_product
