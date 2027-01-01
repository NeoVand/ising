import ChainShape
import PinPhysical
import ChainConvergence

/-!
Pressure exponent for every finite-index shape from the Ising spin sums,
in the scalar perturbative regime. All three refinements, local comparisons,
pressure limit and minimizing direction are constructed in the proof.
-/
open IsingWind IsingWind.Flat IsingTower Filter BulkBridge
open scoped Classical Topology
noncomputable section
namespace PeriodChain
variable {k p h : ℝ} (hr : Spin.Regime p (Spin.bond k) (Spin.activity k h))
include hr

theorem periodic_shape (hh : 0 ≤ h) :
    ∃ P : ℝ, ∀ (Δ : AddSubgroup Cubic) [Δ.FiniteIndex]
      [∀ n, Fintype (Cubic ⧸ family Δ n)] [∀ n, DecidableEq (Cubic ⧸ family Δ n)],
      let f := fun n => pressure (family Δ n) TilePressure.axis (fun _ => k) h
      Tendsto f atTop (𝓝 P) ∧ ∃ w ∈ Δ, w ≠ 0 ∧
        (∀ x ∈ Δ, x ≠ 0 → (physical hr).ξ w ≤ (physical hr).ξ x) ∧
        Rate (fun n => f n - P) ((physical hr).ξ w) ∧
        Tendsto (fun n : ℕ => -Real.log (f n - P) / n) atTop (𝓝 ((physical hr).ξ w)) := by
  obtain ⟨P,hP⟩ := TilePressure.bulk_pressure k h
  refine ⟨P,?_⟩
  intro Δ _ _ _ f
  have hs : localLaw hr TilePressure.axis (fun _ => k) h := by
    intro Γ _ _ _ c
    exact HardPin.local_spin hr Γ hh c
  obtain ⟨w,hw,hne,hmin⟩ := shortest_period hr Δ
  have hq := pressure_rate hr Δ hs (hP Δ) w hw hne hmin
  exact ⟨hP Δ,w,hw,hne,hmin,hq,hq.limit⟩

end PeriodChain
#print axioms PeriodChain.periodic_shape
