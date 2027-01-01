import IsingBounds.Limit

/-! Local charts and the single-spin insertion rule on the cubic lattice. -/
noncomputable section
open Filter
namespace IsingBounds.Local

abbrev Site := Fin 3 → ℤ
abbrev Pattern := Site → Bool

def step (i : Fin 3) : Site := Pi.single i 1

def observe {V : Type} [DecidableEq V] (π : Site → V) (S : Finset V) : Pattern :=
  fun x => decide (π x ∈ S)

/-- Change in activity on inserting a down spin. Here u = exp(-2K). -/
def cost (u : ℝ) (x : Site) (σ : Pattern) : ℝ :=
  ∏ i : Fin 3, (if σ (x + step i) then u⁻¹ else u) *
    (if σ (x - step i) then u⁻¹ else u)

/-- Every fixed finite set of coordinates can eventually be charted
injectively at every vertex, preserving the single-site update. -/
def CubicFamily (b : ℕ → Box) (u : ℝ) : Prop :=
  ∀ T : Finset Site, ∀ᶠ L in atTop, ∀ v : Fin (b L).size,
    ∃ π : Site → Fin (b L).size, π 0 = v ∧ Set.InjOn π ↑T ∧
      ∀ x ∈ T, ∀ S : Finset (Fin (b L).size), π x ∉ S →
        (b L).activity (insert (π x) S) = (b L).activity S * cost u x (observe π S)

end IsingBounds.Local
