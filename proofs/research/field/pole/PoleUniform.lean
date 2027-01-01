import PoleContour

/-! Compact sets of real parameters give uniform constants by
continuity on the product with the outer circle only. -/
noncomputable section
open Metric Filter Topology
namespace Pole
variable {X : Type*} [TopologicalSpace X] {G : X → ℂ → ℂ} {r : X → ℂ}
  {R : ℝ} {A : Set X}

theorem outer_bound (hA : IsCompact A) (hR : 1 < R) (f : X × ℂ → ℂ)
    (h : ∀ y ∈ A, ∀ z ∈ sphere (0:ℂ) R, ContinuousAt f (y,z)) :
    ∀ᶠ C in atTop, ∀ y ∈ A, ∀ z ∈ sphere (0:ℂ) R, ‖f (y,z)‖ ≤ C/R := by
  have hk := hA.prod (isCompact_sphere (0:ℂ) R)
  have hc : ContinuousOn f (A ×ˢ sphere (0:ℂ) R) :=
    fun u hu => (h u.1 hu.1 u.2 hu.2).continuousWithinAt
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hc
  filter_upwards [eventually_ge_atTop (M*R)] with C hC
  intro y hy z hz
  exact (hM (y,z) ⟨hy,hz⟩).trans ((le_div_iff₀ (show 0 < R by linarith)).mpr hC)

theorem uniform_active (hA : IsCompact A) (hR : 1 < R)
    (H : ∀ y ∈ A, Isolated G r R y) :
    ∀ᶠ C in atTop, ∀ y ∈ A, AnalyticOnNhd ℂ (G y) (closedBall 0 R) ∧
      Active (G y) (r y) R C := by
  let f := fun u : X × ℂ => quot (G u.1) u.2 - kernel (r u.1) u.2
  have hc : ∀ y ∈ A, ∀ z ∈ sphere (0:ℂ) R, ContinuousAt f (y,z) := by
    intro y hy z hz
    have h := H y hy
    have hd := h.disk z (sphere_subset_closedBall hz)
    have hr : r y ≠ z := by
      intro he
      have hi := mem_ball.mp h.inside
      rw [he,mem_sphere.mp hz] at hi
      exact lt_irrefl _ hi
    have hn : G y z ≠ 0 :=
      fun hv => hr (h.unique z (sphere_subset_closedBall hz) hv).symm
    have ht : ContinuousAt (fun u : X × ℂ => r u.1 - u.2) (y,z) :=
      (h.cont.comp continuousAt_fst).sub continuousAt_snd
    exact (hd.vertical.div hd.joint hn).neg.sub (ht.inv₀ (sub_ne_zero.mpr hr))
  filter_upwards [outer_bound hA hR f hc] with C hC
  intro y hy
  have h := H y hy
  exact ⟨fun z hz => (h.disk z hz).analytic,h.inside,h.root,h.simple,h.unique,hC y hy⟩

theorem uniform_inactive (hA : IsCompact A) (H : ∀ y ∈ A, GoodDisk G y)
    (hn : ∀ y ∈ A, ∀ z ∈ closedBall (0:ℂ) 1, G y z ≠ 0) :
    ∃ R : ℝ, 1 < R ∧ ∀ᶠ C in atTop, ∀ y ∈ A,
      AnalyticOnNhd ℂ (G y) (closedBall 0 R) ∧ Inactive (G y) R C := by
  obtain ⟨R,hR,h⟩ := enlarge_free hA H hn
  let f := fun u : X × ℂ => quot (G u.1) u.2
  have hc : ∀ y ∈ A, ∀ z ∈ sphere (0:ℂ) R, ContinuousAt f (y,z) := by
    intro y hy z hz
    obtain ⟨hd,hne⟩ := h y hy z (sphere_subset_closedBall hz)
    exact (hd.vertical.div hd.joint hne).neg
  refine ⟨R,hR,?_⟩
  filter_upwards [outer_bound hA hR f hc] with C hC
  intro y hy
  exact ⟨fun z hz => (h y hy z hz).1.analytic,fun z hz => (h y hy z hz).2,hC y hy⟩

end Pole
#print axioms Pole.outer_bound
#print axioms Pole.uniform_active
#print axioms Pole.uniform_inactive
