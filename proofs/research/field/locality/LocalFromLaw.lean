import LocalJoint
import LocalHeight
import LocalDisk
import LocalTilt

/-! The series, its disk, and the uniform tilt now follow from
one exponential height moment and centering on each height. -/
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

theorem from_law (hκ : 0 < κ) (hh : 0 < h)
    (hwords : ∀ t, 0 < t → ∀ u, Nonempty (Witnesses p κ h m t u)) (hm : Ω x = m)
    (hp : Pole.Positive p) (hs : HasSum (Pole.massAt p) 1)
    (hv : 0 < Pole.massAt p (1,0)) (h₁ : 0 < Pole.massAt p (2,1,0))
    (h₂ : 0 < Pole.massAt p (2,0,1))
    (hu : ∀ y u, ‖χ y u‖ = 1) (ht : ∀ y, χ y 0 = 1)
    (hc : ∀ u, Continuous (fun y => χ y u))
    (hsep : ∀ y, χ y (1,0) = 1 → χ y (0,1) = 1 → y = x)
    (hcone : Pole.Cone p M) (hz : Pole.Centered p) (ha : 0 < a) (htail : Pole.Moment p a)
    (hroot : ∀ᶠ y in 𝓝 x, ContinuousAt Ω y ∧ Pole.canonical p χ y (Pole.radial m Ω y) = 0)
    (hk : 1 ≤ k) :
    ∃ U ∈ 𝓝 x, ∀ I J : Set X, IsCompact I → IsCompact J → I ⊆ U → x ∉ J →
      ∃ γ : ℝ, 0 < γ ∧ γ < log (cosh (2*h)) ∧ ∀ᶠ B in atTop, ∀ δ ≤ γ,
      ∀ (D : ∀ n, Dispersion n) (Y : ∀ n, Mom n → X),
        Labels χ Ω x I J D Y →
        (∀ᶠ n in atTop, ∀ [NeZero n], FieldGlue.Boxes κ h m δ B k p n) →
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
  have hr : 1 < exp (a/2) := one_lt_exp_iff.mpr (half_pos ha)
  have hd := Pole.disk_summable hp ha htail
  have H : Pole.LawSeries p (Pole.canonical p χ) χ x :=
    ⟨hp,hs,hv,h₁,h₂,hu,ht,hsep,Pole.canonical_series hp hu hr hd⟩
  obtain ⟨θ,hθ,hτ⟩ := Pole.tilt_exists hp hs hcone hz ha htail
  exact from_geometry hκ hh hwords hm H (Pole.canonical_disk hp hu hc hr hd)
    hroot hcone hτ hθ hk

end FieldParity.Local
#print axioms FieldParity.Local.from_law
