import ColorLee
import ColorFlip

/-! The Lee–Yang coefficients on every finite periodic cubic quotient.
The edge count includes all three indexed positive directions, even
when quotienting makes two bonds parallel or makes one a loop. -/
noncomputable section
open IsingCover IsingCover.Periodic IsingWind IsingWind.Flat TilePressure
open Finset Real
namespace FieldColor

def series (K : ℝ) (p : ℝ → ℝ) : Prop :=
  ∃ a : ℕ → ℝ, (∀ j, |a j| ≤ 1) ∧
    ∀ h : ℝ, 0 < h → p h = K+h - ∑' j, a j * (exp (-2*h))^j

theorem lattice_series (Γ : AddSubgroup Cubic) [Fintype (Cubic ⧸ Γ)]
    [DecidableEq (Cubic ⧸ Γ)] {k : ℝ} (hk : 0 ≤ k) :
    series (3*k) (fun h => pressure Γ axis (fun _ => k) h) := by
  let G := Periodic.lattice Γ axis (fun _ => k) 0
  let N : ℝ := Fintype.card (Cubic ⧸ Γ)
  have hn : N ≠ 0 := by unfold N; positivity
  have hK : (∑ e, G.K e) = N * 3 * k := by
    simp [G,Periodic.lattice,N,Fintype.card_prod]
  obtain ⟨a,_,ha,hs⟩ := G.lee (fun _ => hk)
  refine ⟨a,ha,?_⟩
  intro h hh
  change Real.log (G.withField h).Z / N = _
  rw [hs h hh,hK,div_eq_iff hn]
  unfold N
  ring

end FieldColor
#print axioms FieldColor.lattice_series
