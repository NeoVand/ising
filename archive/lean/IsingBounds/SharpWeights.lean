import IsingBounds.Finite

/-! # Zero-field expansion of the integrated geometric filter -/
noncomputable section
open Finset Set MeasureTheory
namespace IsingBounds.Sharp

def weightFn (n j : ℕ) (t : ℝ) :=
  (t^(j-1) - t^(2*n-j-1))/(1+t^n)^2

def weight (n j : ℕ) : ℝ :=
  if j < n then (j:ℝ) * ∫ t in (0:ℝ)..1, weightFn n j t else 0

def base (n : ℕ) (t : ℝ) := t^(n-1)/(1+t^n)

theorem base_integral {n : ℕ} (hn : 0 < n) :
    (∫ t in (0:ℝ)..1, base n t) = Real.log 2 / (n:ℝ) := by
  let f : ℝ → ℝ := fun t => Real.log (1+t^n)/(n:ℝ)
  have hd : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt f (base n x) x := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hx0 := hx.1
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have h := (((hasDerivAt_pow n x).const_add 1).log
      (show 1+x^n ≠ 0 by positivity)).div_const (n:ℝ)
    convert h using 1
    unfold base
    field_simp
  have hc : ContinuousOn (base n) (uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    unfold base
    fun_prop (disch := intro x hx; have := hx.1; positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp [f,zero_pow hn.ne', one_add_one_eq_two]

theorem expansion (G : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    upper G n 1 = Real.log 2 / (n:ℝ) -
      ∑ j ∈ range n, (G j / (j:ℝ)) * weight n j := by
  let g := fun i t => G (i+1) * weightFn n (i+1) t
  have hb : ContinuousOn (base n) (uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    unfold base
    fun_prop (disch := intro x hx; have := hx.1; positivity)
  have hg (i : ℕ) : ContinuousOn (g i) (uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    unfold g weightFn
    fun_prop (disch := intro x hx; have := hx.1; positivity)
  have hs : ContinuousOn (fun t => ∑ i ∈ range (n-1), g i t) (uIcc 0 1) :=
    continuousOn_finsetSum _ fun i _ => hg i
  have h : upper G n 1 = ∫ t in (0:ℝ)..1,
      base n t - ∑ i ∈ range (n-1), g i t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have ht0 := ht.1
    simp only [density,base,g,weightFn,Nat.add_sub_cancel,← mul_div_assoc,← sum_div]
    rw [show 2*n-1 = n-1+n by omega, pow_add]
    field_simp
  rw [h, intervalIntegral.integral_sub hb.intervalIntegrable hs.intervalIntegrable,
      intervalIntegral.integral_finsetSum (f := g) (fun i _ => (hg i).intervalIntegrable),
      base_integral hn]
  congr 1
  have hz (f : ℕ → ℝ) : ∑ j ∈ range n, f j = (∑ j ∈ range (n-1), f (j+1)) + f 0 := by
    simpa only [Nat.sub_add_cancel hn] using sum_range_succ' f (n-1)
  rw [hz]
  simp only [Nat.cast_zero, div_zero, zero_mul, add_zero]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  dsimp [g]
  rw [intervalIntegral.integral_const_mul, weight, ite_eq_left (by omega)]
  push_cast
  field_simp

end IsingBounds.Sharp

