import PoleShift
import Mathlib.Analysis.Calculus.MeanValue

/-! A compact unit disk with no exceptional points away from a
controlled branch admits a common enlarged contour. -/
noncomputable section
open Filter Topology Metric
namespace Pole

variable {X : Type*} [TopologicalSpace X] {A : Set X} {P : X → ℂ → Prop}

/-- A local property near the whole closed unit disk holds on a
uniformly larger disk for a compact family of parameters. -/
theorem enlarge (hA : IsCompact A)
    (hP : ∀ x ∈ A, ∀ z ∈ closedBall (0:ℂ) 1, ∀ᶠ u : X × ℂ in 𝓝 (x,z), P u.1 u.2) :
    ∃ R : ℝ, 1 < R ∧ ∀ x ∈ A, ∀ z ∈ closedBall (0:ℂ) R, P x z := by
  let K := A ×ˢ closedBall (0:ℂ) 1
  have hK : IsCompact K := hA.prod (isCompact_closedBall _ _)
  have h : ∀ᶠ R : ℝ in 𝓝 1, ∀ y ∈ K, P y.1 ((R:ℂ)*y.2) := by
    apply hK.eventually_forall_of_forall_eventually
    rintro ⟨x,z⟩ ⟨hx,hz⟩
    have ht : Tendsto (fun u : ℝ × (X × ℂ) => (u.2.1, (u.1:ℂ)*u.2.2))
        (𝓝 (1,(x,z))) (𝓝 (x,z)) := by
      have hu : Continuous (fun u : ℝ × (X × ℂ) => (u.2.1, (u.1:ℂ)*u.2.2)) := by
        fun_prop
      simpa using hu.tendsto (1,(x,z))
    exact ht.eventually (hP x hx z hz)
  obtain ⟨R,hR,H⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < x from self_mem_nhdsWithin).and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  change 1 < R at hR
  refine ⟨R,hR,?_⟩
  have hr : 0 < R := by linarith
  intro x hx z hz
  have hz' : z/(R:ℂ) ∈ closedBall (0:ℂ) 1 := by
    rw [mem_closedBall,dist_zero_right,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,
      div_le_iff₀ hr,one_mul]
    simpa [mem_closedBall] using hz
  have hne : (R:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simpa [mul_div_cancel₀ _ hne] using H (x,z/(R:ℂ)) ⟨hx,hz'⟩

theorem disk_near {x : X}
    (hp : ∀ z ∈ closedBall (0:ℂ) 1, ∀ᶠ u : X × ℂ in 𝓝 (x,z), P u.1 u.2) :
    ∃ R : ℝ, 1 < R ∧ ∀ᶠ y in 𝓝 x, ∀ z ∈ closedBall (0:ℂ) R, P y z := by
  obtain ⟨R,hR,h⟩ := enlarge (P := fun y z => ∀ᶠ u : X × ℂ in 𝓝 (y,z), P u.1 u.2)
    (isCompact_singleton (x := x)) (by
      rintro _ rfl z hz
      exact (hp z hz).eventually_nhds)
  exact ⟨R,hR,(isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    (h x rfl)⟩

end Pole
#print axioms Pole.enlarge
#print axioms Pole.disk_near
