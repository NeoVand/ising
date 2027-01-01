import Band
import Omitted

/-! One unselected, sufficiently large eigenvalue suffices. Two orthogonal
modes in the same character sector give such a mode independent of tie
breaking. The conditions are finite and explicit. -/
open IsingBand IsingOmitted IsingDiagonal Finset
noncomputable section
namespace IsingThreshold
variable {n : ℕ} (S : Spectrum n) {x : Box} {e : ℝ}

theorem moment : S.trace (2*n) ≤ (S.trace n)^2 := by
  have bound : ∀ i ∈ S.modes, S.val i ^ n ≤ S.trace n := by
    intro i hi
    exact single_le_sum (f:=fun j => S.val j^n)
      (fun j hj => pow_nonneg (S.nonneg j hj) _) hi
  calc
    _ ≤ ∑ i ∈ S.modes, S.val i^n*S.trace n := by
      apply sum_le_sum
      intro i hi
      rw [two_mul, pow_add]
      exact mul_le_mul_of_nonneg_left (bound i hi) (pow_nonneg (S.nonneg i hi) _)
    _ = _ := by rw [← sum_mul,sq]; rfl

theorem omitted_lower {i j : S.Mode} (hi : i ∈ S.modes) (hj : j ∈ S.modes)
    (hne : i ≠ j) (hm : S.mom i = S.mom j) :
    min (S.val i^n) (S.val j^n) ≤ S.trace n-S.band n := by
  classical
  rw [S.trace_split]
  have one : ∀ k ∈ S.rest, S.val k^n ≤ ∑ a ∈ S.rest, S.val a^n := by
    intro k hk
    exact single_le_sum (f:=fun a => S.val a^n)
      (fun a ha => pow_nonneg (S.nonneg a (S.rest_subset ha)) _) hk
  by_cases h : i ∈ S.rest
  · exact (min_le_left _ _).trans (one i h)
  apply (min_le_right _ _).trans
  apply one
  refine mem_sdiff.mpr ⟨hj,?_⟩
  intro h'
  obtain ⟨q,_,eqj⟩ := mem_image.mp h'
  have hip : i ∈ univ.image S.pick := by
    by_contra hno
    exact h (mem_sdiff.mpr ⟨hi,hno⟩)
  obtain ⟨p,_,eqi⟩ := mem_image.mp hip
  rw [← eqi, ← eqj, S.pick_mom, S.pick_mom] at hm
  exact hne (eqi.symm.trans ((congrArg S.pick hm).trans eqj))

theorem from_spectrum (g : Box.Inputs x e)
    (h1 : x.V*(x.cube-x.cyl) = Real.log (1+S.trace n))
    (h2 : 2*x.V*(x.long-x.cyl) = Real.log (1+S.trace (2*n))) :
    Trace x (S.trace n) (S.trace (2*n)) :=
  ⟨g.volume, S.trace_nonneg _, ⟨S.trace_nonneg _,moment S⟩, h1,h2⟩

theorem same_sector_failure (g : Box.Inputs x e)
    (h1 : x.V*(x.cube-x.cyl) = Real.log (1+S.trace n))
    (h2 : 2*x.V*(x.long-x.cyl) = Real.log (1+S.trace (2*n)))
    {i j : S.Mode} (hi : i ∈ S.modes) (hj : j ∈ S.modes)
    (hne : i ≠ j) (hm : S.mom i = S.mom j)
    (hd : 15*e < x.diag)
    (large : 2*x.diag+30*e+7*(S.trace n)^2 < 4*min (S.val i^n) (S.val j^n)) :
    x.bulk < estimate x (S.band n) ∧
      |x.hat - x.bulk| < |estimate x (S.band n) - x.bulk| :=
  worse (from_spectrum S g h1 h2) g (by linarith [omitted_lower S hi hj hne hm]) hd

end IsingThreshold
#print axioms IsingThreshold.moment
#print axioms IsingThreshold.omitted_lower
#print axioms IsingThreshold.from_spectrum
#print axioms IsingThreshold.same_sector_failure

