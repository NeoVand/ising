import PoleIsolate

/-! Around the distinguished frequency, isolate the moving zero on
one fixed enlarged disk. On compact sets of other frequencies enlarge
the disk using nonvanishing alone. -/
noncomputable section
open Metric Filter Topology
namespace Pole
variable {X : Type*} [TopologicalSpace X] {G : X → ℂ → ℂ} {x : X} {r : X → ℂ}

structure LocalRoot (G : X → ℂ → ℂ) (x : X) (r : X → ℂ) : Prop where
  at_center : r x = 1
  simple : deriv (G x) 1 ≠ 0
  regular : ∀ᶠ y in 𝓝 x, ContinuousAt r y ∧ G y (r y) = 0
  only : ∀ z ∈ closedBall (0:ℂ) 1, G x z = 0 → z = 1

structure Isolated (G : X → ℂ → ℂ) (r : X → ℂ) (R : ℝ) (y : X) : Prop where
  disk : ∀ z ∈ closedBall (0:ℂ) R, Regular G y z
  inside : r y ∈ ball (0:ℂ) R
  cont : ContinuousAt r y
  root : G y (r y) = 0
  simple : deriv (G y) (r y) ≠ 0
  unique : ∀ z ∈ closedBall (0:ℂ) R, G y z = 0 → z = r y

theorem LocalRoot.isolate (L : LocalRoot G x r) (H : GoodDisk G x) :
    ∃ R : ℝ, 1 < R ∧ ∀ᶠ y in 𝓝 x, Isolated G r R y := by
  obtain ⟨ρ,hρ,hinj⟩ := H.local_inj L.simple
  have hc := L.regular.self_of_nhds.1
  have hlocal : ∀ᶠ y in 𝓝 x, r y ∈ ball (1:ℂ) ρ :=
    hc.preimage_mem_nhds (by rw [L.at_center]; exact ball_mem_nhds _ hρ)
  have hp : ∀ z ∈ closedBall (0:ℂ) 1, ∀ᶠ u : X × ℂ in 𝓝 (x,z),
      Regular G u.1 u.2 ∧ (G u.1 u.2 = 0 → u.2 = r u.1) := by
    intro z hz
    refine (H z hz).and ?_
    by_cases he : z = 1
    · subst z
      have h1 : Tendsto Prod.fst (𝓝 (x,(1:ℂ))) (𝓝 x) := continuous_fst.tendsto _
      have h2 : Tendsto Prod.snd (𝓝 (x,(1:ℂ))) (𝓝 1) := continuous_snd.tendsto _
      filter_upwards [h1.eventually hinj,h1.eventually hlocal,h1.eventually L.regular,
        h2.eventually (show ∀ᶠ z in 𝓝 (1:ℂ), z ∈ ball 1 ρ from ball_mem_nhds _ hρ)]
        with u hi hr hg hu hzero using hi hu hr (hzero.trans hg.2.symm)
    · have hn : G x z ≠ 0 := fun h => he (L.only z hz h)
      filter_upwards [(H z hz).self_of_nhds.joint.eventually_ne hn]
        with u hu hzero using (hu hzero).elim
  obtain ⟨R,hR,h⟩ := disk_near (x := x) (P := fun y z =>
    Regular G y z ∧ (G y z = 0 → z = r y)) hp
  have hr : r x ∈ ball (0:ℂ) R := by simp [L.at_center,mem_ball,hR]
  have hv := (H (r x) (by simp [mem_closedBall,L.at_center])).self_of_nhds.vertical
  have hs : deriv (G x) (r x) ≠ 0 := by rw [L.at_center]; exact L.simple
  have ht : Tendsto (fun y => (y,r y)) (𝓝 x) (𝓝 (x,r x)) :=
    tendsto_id.prodMk_nhds hc.tendsto
  have hi : ∀ᶠ y in 𝓝 x, r y ∈ ball (0:ℂ) R := hc.preimage_mem_nhds (isOpen_ball.mem_nhds hr)
  refine ⟨R,hR,?_⟩
  filter_upwards [h,hi,L.regular,ht.eventually (hv.eventually_ne hs)] with y hy hb hreg hd
  exact ⟨fun z hz => (hy z hz).1,hb,hreg.1,hreg.2,hd,fun z hz => (hy z hz).2⟩

theorem enlarge_free {B : Set X} (hB : IsCompact B) (H : ∀ y ∈ B, GoodDisk G y)
    (hn : ∀ y ∈ B, ∀ z ∈ closedBall (0:ℂ) 1, G y z ≠ 0) :
    ∃ R : ℝ, 1 < R ∧ ∀ y ∈ B, ∀ z ∈ closedBall (0:ℂ) R, Regular G y z ∧ G y z ≠ 0 := by
  apply enlarge hB
  intro y hy z hz
  have h := H y hy z hz
  exact h.and (h.self_of_nhds.joint.eventually_ne (hn y hy z hz))

end Pole
#print axioms Pole.LocalRoot.isolate
#print axioms Pole.enlarge_free
