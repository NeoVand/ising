import IsingBounds.Circle
import IsingBounds.Roots
import IsingBounds.Limit

/-! The finite theorem starts with a list of ferromagnetic bonds encoded by Ferro.
Neither a circle hypothesis nor an assumed magnetization bound is needed. -/
noncomputable section
open Finset Set
namespace IsingBounds
variable {N : ℕ} {a : Finset (Fin N) → ℝ}

def Ferro.box (f : Ferro a) (hn : 0 < N) : Box :=
  boxOfDisk hn a f.empty f.nonneg f.compl (fun _ h => f.disk h)

theorem finite_pressure (hN : 0 < N) (f : Ferro a) (n : ℕ) (hn : 0 < n)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    let G := (f.box hN).G
    let p := Real.log (partition a r) / N
    (0 ≤ upper G n r - p ∧ upper G n r - p ≤ width n r) ∧
    (|(upper G n r - width n r / 2) - p| ≤ width n r / 2 ∧
       width n r / 2 ≤ 1/(2*n)) ∧
    |p - seriesPartial G (n-1) r| ≤ seriesTail (n-1) r := by
  have h := (f.box hN).interval hn hr
  exact ⟨h, midpoint_error _ _ _ hn hr h, (f.box hN).series (n-1) hr⟩

theorem finite_zero (hN : 0 < N) (f : Ferro a) :
    Real.log (partition a 1) / N =
      3/4 - ∑' k : ℕ, D (f.box hN).G (k+2) / (((k:ℝ)+1)*(k+2)*(k+3)) := by
  let b := f.box hN
  exact seriesZero_eq b.G b.p b.M b.p_zero b.p_cont b.p_deriv b.bounds
    (fun _ h => D_hasSum b.w b.angle b.w_sum h.1.le h.2)

theorem finite_field (hN : 0 < N) (f : Ferro a) (n : ℕ) (hn : 0 < n) (h c : ℝ) :
    let r := Real.exp (-2*|h|)
    let p := c + |h| + Real.log (partition a r) / N
    let u := c + |h| + upper (f.box hN).G n r
    0 ≤ u - p ∧ u - p ≤ 2*r^n/(n*(1+r^n)) := by
  have hr : Real.exp (-2*|h|) ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg h])⟩
  dsimp only
  rw [add_sub_add_left_eq_sub]
  exact (finite_pressure hN f n hn _ hr).1

end IsingBounds
