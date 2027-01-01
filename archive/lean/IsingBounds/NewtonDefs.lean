import IsingBounds.Spectrum
import Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section
open PowerSeries
namespace IsingBounds.Box

def weighted (b : Box) (f : Finset (Fin b.size) → ℝ) : PowerSeries ℝ :=
  ∑ S, C (b.activity S * f S) * X ^ S.card

def expect (b : Box) (f : Finset (Fin b.size) → ℝ) : PowerSeries ℝ :=
  b.weighted f * (b.weighted (fun _ => 1))⁻¹

def spin (b : Box) (v : Fin b.size) (S : Finset (Fin b.size)) : ℝ :=
  if v ∈ S then 1 else 0

@[simp] theorem weighted_constantCoeff (b : Box) (f : Finset (Fin b.size) → ℝ) :
    constantCoeff (b.weighted f) = f ∅ := by
  unfold weighted
  rw [map_sum, Finset.sum_eq_single ∅]
  · simp [b.empty]
  · intro S _ hS
    simp [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS))]
  · simp

theorem expect_const (b : Box) (c : ℝ) : b.expect (fun _ => c) = C c := by
  have he : b.weighted (fun _ => c) = C c * b.weighted (fun _ => 1) := by
    unfold weighted
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    simp only [map_mul, mul_one]
    ring
  rw [expect, he, mul_assoc, PowerSeries.mul_inv_cancel _ (by simp), mul_one]

end IsingBounds.Box
