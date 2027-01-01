import PoleSample

/-! Unit-disk aperiodicity from the three atoms in §6.2. -/
noncomputable section
open Filter Metric Topology IsingBand WindingBand
namespace Pole

def massAt (p : Law) (v : ℕ × Offset) := (p v.1).coeff v.2
def phase (χ : Offset → ℂ) (z : ℂ) (v : ℕ × Offset) := χ v.2 * z^v.1

variable {X : Type*} {p : Law} {G : X → ℂ → ℂ} {χ : X → Offset → ℂ}
  {x y : X} {z : ℂ}

structure LawSeries (p : Law) (G : X → ℂ → ℂ) (χ : X → Offset → ℂ) (x : X) : Prop where
  law : Positive p
  probability : HasSum (massAt p) 1
  vertical : 0 < massAt p (1,0)
  first : 0 < massAt p (2,1,0)
  second : 0 < massAt p (2,0,1)
  unitary : ∀ y u, ‖χ y u‖ = 1
  trivial : ∀ y, χ y 0 = 1
  separates : ∀ y, χ y (1,0) = 1 → χ y (0,1) = 1 → y = x
  series : ∀ y, ∀ z ∈ closedBall (0:ℂ) 1,
    HasSum (fun v => (massAt p v:ℂ) * phase (χ y) z v) (1 - G y z)

theorem LawSeries.small (H : LawSeries p G χ x)
    (hz : z ∈ closedBall (0:ℂ) 1) (v : ℕ × Offset) :
    ‖phase (χ y) z v‖ ≤ 1 := by
  rw [phase,norm_mul,H.unitary,one_mul,norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (by simpa [mem_closedBall] using hz)

theorem LawSeries.defect (H : LawSeries p G χ x) (y : X)
    (hz : z ∈ closedBall (0:ℂ) 1) (v : ℕ × Offset) :
    massAt p v * (1-(phase (χ y) z v).re) ≤ (G y z).re := by
  let f := fun u => massAt p u * (1-(phase (χ y) z u).re)
  have hf : HasSum f (G y z).re := by
    have hh := H.probability.sub (Complex.hasSum_re (H.series y z hz))
    simpa [f,mul_sub] using hh
  have hp (u) : 0 ≤ f u := mul_nonneg (H.law.nonneg _ _) (sub_nonneg.mpr
    ((Complex.re_le_norm _).trans (H.small hz u)))
  have hu := hf.summable.sum_le_tsum {v} (fun u _ => hp u)
  simpa only [Finset.sum_singleton,hf.tsum_eq] using hu

theorem LawSeries.rigid (H : LawSeries p G χ x)
    (hz : z ∈ closedBall (0:ℂ) 1) (he : G y z = 0) {v : ℕ × Offset}
    (hv : 0 < massAt p v) : phase (χ y) z v = 1 := by
  have hd := H.defect y hz v
  rw [he,Complex.zero_re] at hd
  have hn := H.small (y := y) hz v
  have hr : (phase (χ y) z v).re = 1 := by
    apply le_antisymm ((Complex.re_le_norm _).trans hn)
    by_contra! hh
    exact (mul_pos hv (sub_pos.mpr hh)).not_ge hd
  apply Complex.ext
  · exact hr
  · rw [Complex.one_im]
    have hl := Complex.sq_norm_sub_sq_re (phase (χ y) z v)
    rw [hr] at hl
    nlinarith [norm_nonneg (phase (χ y) z v)]

theorem LawSeries.unique (H : LawSeries p G χ x)
    (hz : z ∈ closedBall (0:ℂ) 1) (he : G y z = 0) : y = x ∧ z = 1 := by
  have h1 : z = 1 := by simpa [phase,H.trivial] using H.rigid hz he H.vertical
  refine ⟨H.separates y ?_ ?_,h1⟩
  · simpa [phase,h1] using H.rigid hz he H.first
  · simpa [phase,h1] using H.rigid hz he H.second

end Pole
#print axioms Pole.LawSeries.small
#print axioms Pole.LawSeries.defect
#print axioms Pole.LawSeries.rigid
#print axioms Pole.LawSeries.unique
