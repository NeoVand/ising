import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-! # Separation of real phase frequencies

The extra frequency at index n bounds the tail of the prefix of length n.
It can always be chosen as four times the last frequency in a nonempty prefix.
-/

open Finset
namespace IsingPhase

/-- A signed Fourier monomial on a prefix of the frequency list. -/
noncomputable def mode (ω : ℕ → ℝ) (c : ℕ → ℤ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (c i : ℝ) * ω i

/-- The smaller frequencies cannot offset even one copy of the next frequency.
We keep the absolute bound and the separation alternative in one induction. -/
theorem prefix_bounds (ω : ℕ → ℝ) (c : ℕ → ℤ) (n : ℕ)
    (hstart : 4 ≤ ω 0) (hstep : ∀ i < n, 4 * ω i ≤ ω (i+1))
    (hc : ∀ i < n, |c i| ≤ 2) :
    4 ≤ ω n ∧ 3 * |mode ω c n| ≤ 2 * ω n ∧
      ((∀ i < n, c i = 0) ∨ 1 < |mode ω c n|) := by
  induction n with
  | zero =>
    refine ⟨hstart, ?_, Or.inl (by simp)⟩
    simp only [mode, range_zero, sum_empty, abs_zero]
    linarith
  | succ n ih =>
    obtain ⟨hω, hs, hz⟩ := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
      (fun i hi => hc i (Nat.lt_succ_of_lt hi))
    have hnext := hstep n (Nat.lt_succ_self n)
    have hp : 0 ≤ ω n := by linarith
    have hc' : |(c n : ℝ)| ≤ 2 := by exact_mod_cast hc n (Nat.lt_succ_self n)
    have hsum : mode ω c (n+1) = mode ω c n + (c n : ℝ) * ω n := by
      simp only [mode, sum_range_succ]
    rw [hsum]
    refine ⟨by linarith, ?_, ?_⟩
    · have htri := abs_add_le (mode ω c n) ((c n : ℝ) * ω n)
      rw [abs_mul, abs_of_nonneg hp] at htri
      linarith [mul_le_mul_of_nonneg_right hc' hp]
    · by_cases h : c n = 0
      · rw [h, Int.cast_zero, zero_mul, add_zero]
        rcases hz with hz | hz
        · left
          intro i hi
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
          · exact hz i hi
          · exact h
        · exact Or.inr hz
      · right
        have hi : 0 < |c n| := abs_pos.mpr h
        have h1 : 1 ≤ |(c n : ℝ)| := by
          exact_mod_cast (show (1:ℤ) ≤ |c n| by omega)
        have htri := abs_sub (mode ω c n + (c n : ℝ) * ω n) (mode ω c n)
        rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hp] at htri
        linarith [mul_le_mul_of_nonneg_right h1 hp]

/-- Every nonconstant monomial falls outside the triangular Fourier window. -/
theorem nonresonance (ω : ℕ → ℝ) (c : ℕ → ℤ) (n : ℕ)
    (hstart : 4 ≤ ω 0) (hstep : ∀ i < n, 4 * ω i ≤ ω (i+1))
    (hc : ∀ i < n, |c i| ≤ 2) (hne : ∃ i < n, c i ≠ 0) :
    1 < |mode ω c n| := by
  obtain ⟨i, hi, hne⟩ := hne
  exact (prefix_bounds ω c n hstart hstep hc).2.2.resolve_left (fun h => hne (h i hi))

open scoped Classical

/-- The triangular window is exactly the indicator of coordinatewise cancellation. -/
theorem triangular_projection (ω : ℕ → ℝ) (c : ℕ → ℤ) (n : ℕ)
    (hstart : 4 ≤ ω 0) (hstep : ∀ i < n, 4 * ω i ≤ ω (i+1))
    (hc : ∀ i < n, |c i| ≤ 2) :
    max (1 - |mode ω c n|) 0 = if ∀ i < n, c i = 0 then 1 else 0 := by
  by_cases hz : ∀ i < n, c i = 0
  · have hm : mode ω c n = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hz i (mem_range.mp hi), Int.cast_zero, zero_mul]
    rw [ite_eq_left hz, hm, abs_zero, sub_zero, max_eq_left zero_le_one]
  · have h := (prefix_bounds ω c n hstart hstep hc).2.2.resolve_left hz
    rw [ite_eq_right hz, max_eq_right (by linarith : 1 - |mode ω c n| ≤ 0)]

end IsingPhase

#print axioms IsingPhase.prefix_bounds
#print axioms IsingPhase.nonresonance
#print axioms IsingPhase.triangular_projection
