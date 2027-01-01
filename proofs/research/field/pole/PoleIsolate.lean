import PoleTube

/-! A simple zero remains isolated from all other zeros under small
parameter changes. The proof uses only continuity of the vertical
derivative and a mean value estimate on a fixed complex ball. -/
noncomputable section
open Metric Filter Topology
namespace Pole

theorem injective_ball {G : ℂ → ℂ} {a : ℂ} {r : ℝ} (ha : a ≠ 0)
    (h : ∀ z ∈ ball (1:ℂ) r, DifferentiableAt ℂ G z ∧ ‖deriv G z-a‖ < ‖a‖/2) :
    Set.InjOn G (ball 1 r) := by
  intro x hx y hy he
  by_contra hn
  let f := fun z => G z - a*z
  have hd (z) (hz : z ∈ ball (1:ℂ) r) : HasDerivAt f (deriv G z-a) z := by
    have hh := (h z hz).1.hasDerivAt.sub ((hasDerivAt_id' z).const_mul a)
    rw [mul_one] at hh
    exact hh
  have hb := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hd z hz).differentiableAt)
    (fun z hz => by rw [(hd z hz).deriv]; exact (h z hz).2.le)
    (convex_ball _ _) hx hy
  have hi : f y - f x = a * (x-y) := by unfold f; rw [he]; ring
  rw [hi,norm_mul,norm_sub_rev y x] at hb
  have hu : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hv := norm_pos_iff.mpr ha
  nlinarith

variable {X : Type*} [TopologicalSpace X] {G : X → ℂ → ℂ} {x : X} {r : X → ℂ}

structure Regular (G : X → ℂ → ℂ) (x : X) (z : ℂ) : Prop where
  analytic : AnalyticAt ℂ (G x) z
  joint : ContinuousAt (fun u : X × ℂ => G u.1 u.2) (x,z)
  vertical : ContinuousAt (fun u : X × ℂ => deriv (G u.1) u.2) (x,z)

def GoodDisk (G : X → ℂ → ℂ) (x : X) : Prop :=
  ∀ z ∈ closedBall (0:ℂ) 1, ∀ᶠ u : X × ℂ in 𝓝 (x,z), Regular G u.1 u.2

theorem GoodDisk.local_inj (H : GoodDisk G x) (hs : deriv (G x) 1 ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ y in 𝓝 x, Set.InjOn (G y) (ball 1 ρ) := by
  let a := deriv (G x) 1
  have ha : 0 < ‖a‖/2 := half_pos (norm_pos_iff.mpr hs)
  have hv := H 1 (by simp [mem_closedBall])
  have hb : ∀ᶠ u : X × ℂ in 𝓝 (x,(1:ℂ)), ‖deriv (G u.1) u.2-a‖ < ‖a‖/2 := by
    simpa only [mem_ball,dist_eq_norm] using
      (hv.self_of_nhds.vertical.tendsto.eventually (show ∀ᶠ z in 𝓝 a, z ∈ ball a (‖a‖/2) from ball_mem_nhds a ha))
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (hv.and hb)
  obtain ⟨ρ,hρ,hρV⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hU] with y hy
  apply injective_ball hs
  intro z hz
  have hg := hUV (show (y,z) ∈ U ×ˢ V from ⟨hy,hρV hz⟩)
  exact ⟨hg.1.analytic.differentiableAt,hg.2⟩

end Pole
#print axioms Pole.injective_ball
#print axioms Pole.GoodDisk.local_inj
