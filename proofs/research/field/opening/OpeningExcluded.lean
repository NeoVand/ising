import OpeningTorus

/-! Catalogue exclusion on a varying physical graph. -/
noncomputable section
namespace Opening
open FieldGlue Finset IsingCover FieldParity Filter IsingTower
open scoped Classical
variable {κ D L ρ C m c : ℝ} {H : ℕ}

theorem excluded_rare {α : ℝ} (hk : 0 < κ) (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hgap : m+α < m+c-surcharge κ L ρ H) (A : ℝ) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {V E X Y J I : Type} [Fintype V] [Fintype E] [DecidableEq V]
      [DecidableEq E] [NormedAddCommGroup X] [NormedSpace ℝ X] [PseudoMetricSpace Y]
      {U : I → Type}, ∀ (G : Graph V E) (f : Mask E) (T : (Σ i, U i) → V → Bool)
      (S : Finset J) (R : J → Entry V E X Y κ D L ρ C m c H n)
      (drop : Config V E → Finset V) (M : J → StateOn E → Config V E → Prop),
      (∀ e, 0 ≤ G.K e) → (∀ x, 0 ≤ G.h x) →
      (S.card:ℝ) ≤ A*(n:ℝ)^j → Atlas G f T S R drop M →
      (∑ z, prob G z * (drop z).card) ≤ scale (m+α) n →
      excluded G f T ≤ 2 * scale (m+α) n := by
  filter_upwards [expected_rare (D := D) hk hL hC hgap A j] with n he
  intro V E X Y J I _ _ _ _ _ _ _ U G f T S R drop M hK hh hs ha hd
  refine he S R (prob G) (fun z => (omitted G f T z).card)
    (fun z => (drop z).card) M hs (FieldGlue.nonneg G hK hh) ha.card ?_ hd
  intro i hi b hb
  obtain ⟨a⟩ := ha.physical i hi b hb
  rw [ha.graph i hi]
  exact a.bound hk hh

end Opening
#print axioms Opening.excluded_rare
