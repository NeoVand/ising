import RenewEstimate
import RenewReflection
import LocalFromLaw

noncomputable section
open Filter Topology Real Finset Metric IsingBand WindingBand IsingCyclic SpinOverlap SpinSynthesis
open scoped Classical
namespace FieldParity.Local
variable {X : Type} [TopologicalSpace X] {G : X → ℂ → ℂ} {χ : X → Offset → ℂ}
  {x : X} {Ω : X → ℝ} {p : Pole.Law}
variable {R a K L c m : ℝ} {W : Plane → ℂ} {C : ℕ → Offset → ℝ}
variable {κ h b d g : ℝ} {D : ∀ n, Dispersion n}
variable {I J : Set X} {Y : ∀ n, Mom n → X} {σ : Patch R → X}

variable {M k : ℕ}

open Renew TilePressure
/-- Pass from physical letters directly to the joint theorem. The
alphabet supplies one-step ratios, not a normalized renewal law. -/
theorem from_letters {A : Type} {D₀ a₀ ν σ₀ K₀ c₀ L₀ : ℝ} (E : Alphabet A M)
    (hκ : 0 < κ) (hh : 0 < h) (hm : m = lengthRate hκ hh.le (axis 0))
    (P : E.Physical κ h m) (r : E.Reflection)
    (hd : 0 ≤ D₀) (ha : 0 < a₀) (loss : E.Loss D₀ a₀)
    (hν : 0 < ν) (hσ : 0 < σ₀) (hK : 0 ≤ K₀) (few : P.Few ν σ₀ K₀)
    (hc₀ : 0 < c₀) (ends : P.Ends c₀ L₀)
    (hv : ∃ z, E.height z = 1 ∧ E.shift z = 0)
    (h₁ : ∃ z, E.height z = 2 ∧ E.shift z = (1,0))
    (h₂ : ∃ z, E.height z = 2 ∧ E.shift z = (0,1))
    (hΩ : Ω x = m)
    (hu : ∀ y u, ‖χ y u‖ = 1) (ht : ∀ y, χ y 0 = 1)
    (hc : ∀ u, Continuous (fun y => χ y u))
    (hsep : ∀ y, χ y (1,0) = 1 → χ y (0,1) = 1 → y = x)
    (hroot : ∀ᶠ y in 𝓝 x, ContinuousAt Ω y ∧ Pole.canonical E.law χ y (Pole.radial m Ω y) = 0)
    (hk : 1 ≤ k) :
    ∃ U ∈ 𝓝 x, ∀ I J : Set X, IsCompact I → IsCompact J → I ⊆ U → x ∉ J →
      ∃ γ : ℝ, 0 < γ ∧ γ < log (cosh (2*h)) ∧ ∀ᶠ B in atTop, ∀ δ ≤ γ,
      ∀ (D : ∀ n, Dispersion n) (Y : ∀ n, Mom n → X),
        Labels χ Ω x I J D Y →
        (∀ᶠ n in atTop, ∀ [NeZero n], FieldGlue.Boxes κ h m δ B k E.law n) →
        ∀ d g b : ℝ, d < g → g < b → b < 2*m → b < m+δ →
        ∀ (R : ℝ) (hR : 0 < R), R ≤ speed h →
        ∀ (σ : Patch R → X) (W : Plane → ℂ),
        σ (center hR) = x → (∀ z, σ z ∈ I) →
        DifferentiableOn ℂ W (ball 0 R) → (∀ z, W z.val = Ω (σ z)) →
        (∀ z, Ω (σ z) ≤ d) →
        (∀ y, ∃ z : ℕ → Patch R, Tendsto z atTop (𝓝 y) ∧
          ∀ᶠ n in atTop, ∃ q, Here D Y σ n q (z n)) →
        ∀ c L : ℝ, 0 < c → c ≤ speed h → FiniteMatch κ h c L D Y σ →
        Joint κ h m b d g (speed h) 2 (major h + 1 + L) D Y σ Ω (corr κ h) hR := by
  obtain ⟨hs,b,hb,hb'⟩ := P.probability hκ hh.le hm hd ha loss hν hσ hK few hc₀ ends
  have supply {t : ℕ} {u : Offset} (h : ∃ z, E.height z = t ∧ E.shift z = u) :
      0 < Pole.massAt E.law (t,u) := by
    obtain ⟨z,rfl,rfl⟩ := h
    exact E.atom z
  exact from_law hκ hh (fun _ ht u => ⟨P.witness ht u⟩) hΩ E.positive hs
    (supply hv) (supply h₁) (supply h₂) hu ht hc hsep E.supported r.centered hb hb' hroot hk

end FieldParity.Local
#print axioms FieldParity.Local.from_letters
