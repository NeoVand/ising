import IsingBounds.Locality
import IsingBounds.Newton

/-!
# Stabilization of normalized Lee–Yang moments

The order-k value is determined by the local insertion rule on k-1 shells
around each root. Neither transitivity nor a prior bulk limit is needed.
-/

noncomputable section
open Finset Filter
namespace IsingBounds.Local

/-- The zeroth Fourier moment is the total mass. Every positive order is
minus a rooted formal occupation coefficient, determined by the local rule. -/
def localG (u : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else -(spin_local u k).choose

/-- It suffices to chart just the required neighborhood at each root. -/
theorem G_eq_localG (u : ℝ) (b : Box) (k : ℕ)
    (h : ∀ v : Fin b.size, ∃ π : Site → Fin b.size,
      π 0 = v ∧ Chart u b π (scope k {0})) :
    b.G k = localG u k := by
  by_cases hk : k = 0
  · subst k
    simpa [Box.G, moment, localG] using b.w_sum
  have hspin (v : Fin b.size) :
      PowerSeries.coeff k (b.expect (b.spin v)) = (spin_local u k).choose := by
    obtain ⟨π, hπ, hchart⟩ := h v
    rw [← hπ]
    exact (spin_local u k).choose_spec b π hchart
  have hsize : (b.size : ℝ) ≠ 0 := by exact_mod_cast b.hsize.ne'
  rw [b.G_spin k (Nat.pos_of_ne_zero hk), localG, ite_eq_right hk]
  simp only [hspin, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  field_simp

/-- In a family locally equal to the cubic lattice the normalized moments
stabilize exactly, one order at a time. -/
theorem CubicFamily.stable {b : ℕ → Box} {u : ℝ} (h : CubicFamily b u) :
    Stable b (localG u) := by
  intro k
  filter_upwards [h (scope k {0})] with L hL
  exact G_eq_localG u (b L) k hL

end IsingBounds.Local
