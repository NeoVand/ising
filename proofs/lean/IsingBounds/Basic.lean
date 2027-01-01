import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Common normalizations for finite Lee–Yang spectra and pressure approximations. -/
noncomputable section
open Finset

namespace IsingBounds

def poisson (t θ : ℝ) : ℝ := (1-t^2)/(1-2*t*Real.cos θ+t^2)

def moment {ι : Type} [Fintype ι] (w θ : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ i, w i * Real.cos ((k:ℝ)*θ i)

def mag {ι : Type} [Fintype ι] (w θ : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, w i * poisson t (θ i)

def filt (G : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (1 - t^(2*n) + 2 * ∑ j ∈ Finset.range (n-1), G (j+1) *
     (t^(j+1)-t^(2*n-(j+1)))) / (1+t^n)^2

def D (G : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) + 2 * ∑ j ∈ Finset.range (n-1), ((n:ℝ) - (j+1)) * G (j+1)

end IsingBounds
