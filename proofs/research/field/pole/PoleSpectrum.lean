import PoleSample

/-! End-to-end reduction for the pole step. The neighborhood, both
contours, uniform constants and available exponential gap are outputs. -/
noncomputable section
open Filter Metric Topology IsingBand WindingBand
namespace Pole

variable {X : Type*} [TopologicalSpace X] {G : X → ℂ → ℂ} {x : X}
  {Ω : X → ℝ} {p : Law} {κ h m θ : ℝ} {k M : ℕ}

/-- A fixed polynomial allowance includes both rectangular cuts. The
error parameters are chosen after the compact frequency regions. -/
theorem Origin.spectrum (H : Origin m G Ω x) (hκ : 0 < κ) (hp : Positive p)
    (hc : Cone p M) (ht : Tilt p θ) (hθ : 0 < θ) (hk : 1 ≤ k) :
    ∃ U ∈ 𝓝 x, ∀ A B : Set X, IsCompact A → IsCompact B → A ⊆ U → x ∉ B →
      ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ C in atTop, ∀ δ ≤ γ, ∀ F : ∀ n, Dispersion n,
        (∀ᶠ n in atTop, ∀ [NeZero n], Sample p G Ω x A B (F n)) →
        (∀ᶠ n in atTop, ∀ [NeZero n], Cuts κ h m δ C k p n) →
        ∀ d g b : ℝ, m ≤ d → d < g → g < b → b < 2*m → b < m+δ →
        ∃ (s : ∀ n, Spectrum n) (l : ℕ → ℝ), ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
          Result κ h m b d g (F n) (l n) (s n) := by
  obtain ⟨U,hU,h⟩ := H.grid p
  refine ⟨U,hU,?_⟩
  intro A B hA hB hs hx
  obtain ⟨γ,hγ,hgrid⟩ := h A B hA hB hs hx
  refine ⟨min γ (θ/8),lt_min hγ (by positivity),?_⟩
  filter_upwards [hgrid,eventually_ge_atTop (2:ℝ)] with C hg hC
  intro δ hδ F hf he d g b hmd hdg hgb hb hβ
  have hR : Renewal m δ C θ k M p :=
    ⟨hp,hc,ht,hθ.le,hδ.trans (min_le_right _ _),hC,hk⟩
  apply spectrum_of_renewal hκ hmd hdg hgb hb hβ hR _ he
  filter_upwards [hf] with n hn
  intro _
  exact hg δ (hδ.trans (min_le_left _ _)) n (F n) hn

end Pole
#print axioms Pole.Origin.spectrum
