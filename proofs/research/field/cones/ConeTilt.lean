import ConeTiltWeights
import LocalPinnedTilt
import LocalMix

/-! Endpoint exponential moment of the actual marked component. The
common exterior is already integrated in the weight. -/
noncomputable section
open Finset IsingCover FieldParity FieldParity.Local Real
open scoped Classical
namespace ConeMass
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (G : Graph V E) {M : Finset V} {u : V} {h : ℝ}

theorem tilt_bound (hk : ∀ e, 0 ≤ G.K e) (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v)
    (hu : u ∈ M) :
    (∑ x ∈ univ.filter (Valid G M), (1 + cosh (2*h)^x.1.card) * weight G x) ≤ 2 * avg G M := by
  rw [weighted G hu (fun x => 1 + cosh (2*h)^x.1.card)]
  have hz := G.Z_pos
  have he := pinned_tilt G hk hp hh M ∅ u
  rw [show spinSum G ∅ = G.Z by simp [spinSum,monomial,Graph.Z]] at he
  rw [div_le_iff₀ (by positivity : 0 < G.Z^2)]
  refine le_trans ?_ (he.trans_eq ?_)
  · apply sum_le_sum_of_subset_of_nonneg
    · intro z hz'
      obtain ⟨hp',hf,_⟩ := (mem_filter.mp hz').2
      have hs : signs M ∅ = source M := by ext; simp [signs,source]
      exact mem_filter.mpr ⟨mem_univ _,⟨hs.symm ▸ hp',by simp [Pass,base_flux,source]⟩,hf⟩
    intro z _ _
    exact mul_nonneg (add_nonneg zero_le_one (pow_nonneg (cosh_pos _).le _))
      (mass_nonneg G hk (fun v => hp.trans (hh v)) z)
  unfold avg
  field_simp

end ConeMass
#print axioms ConeMass.tilt_bound
