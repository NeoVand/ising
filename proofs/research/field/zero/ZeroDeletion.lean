import ZeroRaise
import GlueDelete
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open FieldGlue
variable [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
def eraseSites (D : Finset V) :=
  profile (onSet G (keep G D)) (fun v => if v ∈ D then 0 else G.h v)

theorem erased_Z (D : Finset V) : ConeMass.tau G D = (eraseSites G D).Z/G.Z := by
  unfold ConeMass.tau Graph.Z
  congr 1
  apply sum_congr rfl
  intro s _
  unfold ConeMass.zcut Graph.weight
  congr 1
  · apply prod_congr rfl
    intro v _
    by_cases hv : v ∈ D <;>
      simp [eraseSites,profile,onSet,ConeMass.site,hv,field]
  apply prod_congr rfl
  intro i _
  by_cases hu : G.src i ∈ D <;> by_cases hv : G.dst i ∈ D <;>
    simp [ConeMass.masked,ConeMass.bond,eraseSites,profile,onSet,keep,hu,hv,interaction]

theorem erased_mono (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v) (D A : Finset V) :
    avg (eraseSites G D) A ≤ avg G A := by
  apply le_trans _ (monotone G hk hh (keep G D) A)
  have hp : ∀ v, 0 ≤ (eraseSites G D).h v := fun v => ite_nonneg le_rfl (hh v)
  have hq (v : V) : (eraseSites G D).h v ≤ G.h v := by
    simp [eraseSites,profile]; split <;> simp [hh]
  exact profile_mono (eraseSites G D) (onK G hk _) hp G.h hq A

theorem tau_decreases (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    (h : V → ℝ) (hu : ∀ v, G.h v ≤ h v) (D : Finset V) :
    ConeMass.tau (profile G h) D ≤ ConeMass.tau G D := by
  let H := eraseSites G D
  let a := (eraseSites (profile G h) D).h
  have hp : ∀ v, 0 ≤ H.h v := fun v => ite_nonneg le_rfl (hh v)
  have ha (v : V) : 0 ≤ a v - H.h v := by
    simp [a,H,eraseSites,profile]; split <;> simp [hu]
  have hb (v : V) : a v - H.h v ≤ h v - G.h v := by
    by_cases hv : v ∈ D <;> simp [a,H,eraseSites,profile,hv,hu]
  have he := normalized_field G H (onK G hk _) hp (erased_mono G hk hh D)
    _ _ ha hb univ ∅
  have hz (F : Graph V E) : spinSum F ∅ = F.Z := by simp [spinSum,monomial,Graph.Z]
  rw [profile_eq,profile_eq,hz,hz,div_le_div_iff₀ H.Z_pos G.Z_pos] at he
  rw [erased_Z,erased_Z,div_le_div_iff₀ (profile G h).Z_pos G.Z_pos,mul_comm
    (eraseSites G D).Z]
  exact he

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.erased_Z
#print axioms FieldParity.Local.Zero.erased_mono
#print axioms FieldParity.Local.Zero.tau_decreases
