import LocalDiskPower

/-! Joint regularity on the whole open disk of convergence. No
differentiability of the parameter-dependent characters is required. -/
noncomputable section
open Filter Metric Topology IsingBand WindingBand
namespace Pole
variable {X : Type*} [TopologicalSpace X] {p : Law} {χ : X → Offset → ℂ} {R : ℝ}

theorem canonical_regular (hp : Positive p) (hu : ∀ y u, ‖χ y u‖ = 1)
    (hc : ∀ u, Continuous (fun y => χ y u)) (hr : 1 < R)
    (hs : Summable (fun v : ℕ × Offset => massAt p v * ((v.1:ℝ)+1) * R^v.1))
    (y : X) {z : ℂ} (hz : z ∈ ball (0:ℂ) R) : Regular (canonical p χ) y z := by
  let U : Set (X × ℂ) := Prod.snd ⁻¹' ball (0:ℂ) R
  have hU : U ∈ 𝓝 (y,z) := (isOpen_ball.preimage continuous_snd).mem_nhds hz
  have hd (x : X) (w : ℂ) (hw : w ∈ ball (0:ℂ) R) := canonical_deriv hp hu hr hs x hw
  have ha : DifferentiableOn ℂ (canonical p χ y) (ball (0:ℂ) R) :=
    fun w hw => (hd y w hw).differentiableAt.differentiableWithinAt
  refine ⟨ha.analyticAt (isOpen_ball.mem_nhds hz),?_,?_⟩
  · let f := fun (v : ℕ × Offset) (a : X × ℂ) => (massAt p v:ℂ) * phase (χ a.1) a.2 v
    have h (v : ℕ × Offset) : ContinuousOn (f v) U :=
      (continuous_const.mul (((hc v.2).comp continuous_fst).mul
        (continuous_snd.pow v.1))).continuousOn
    have ht := continuousOn_tsum h hs (fun v a ha => series_bound hp hu hr a.1 ha v)
    exact continuousAt_const.sub (ht.continuousAt hU)
  let f := fun (v : ℕ × Offset) (a : X × ℂ) => slopeTerm p χ a.1 v a.2
  have h (v : ℕ × Offset) : ContinuousOn (f v) U :=
    (continuous_const.mul (((hc v.2).comp continuous_fst).mul
      (continuous_const.mul (continuous_snd.pow (v.1-1))))).continuousOn
  have ht := continuousOn_tsum h hs (fun v a ha => slope_bound hp hu hr a.1 ha v)
  refine (ht.continuousAt hU).neg.congr ?_
  filter_upwards [hU] with a ha
  exact (hd a.1 a.2 ha).deriv.symm

theorem canonical_disk (hp : Positive p) (hu : ∀ y u, ‖χ y u‖ = 1)
    (hc : ∀ u, Continuous (fun y => χ y u)) (hr : 1 < R)
    (hs : Summable (fun v : ℕ × Offset => massAt p v * ((v.1:ℝ)+1) * R^v.1)) (y : X) :
    GoodDisk (canonical p χ) y := by
  intro z hz
  have h : Prod.snd ⁻¹' ball (0:ℂ) R ∈ 𝓝 (y,z) :=
    (isOpen_ball.preimage continuous_snd).mem_nhds (closedBall_subset_ball hr hz)
  filter_upwards [h] with a ha
  exact canonical_regular hp hu hc hr hs a.1 ha

end Pole
#print axioms Pole.canonical_regular
#print axioms Pole.canonical_disk
