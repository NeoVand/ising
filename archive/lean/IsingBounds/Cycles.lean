import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Finite-coupling obstruction in the two-state transfer-matrix representation. -/
noncomputable section
open Finset Polynomial Filter Topology
namespace IsingBounds.Cycles
abbrev M₂ (R : Type) := Matrix (Fin 2) (Fin 2) R

def transfer (u : ℝ) : M₂ (Polynomial ℝ) := !![1, C u * X; C u, X]
def poly (u : ℝ) (n : ℕ) := ((transfer u)^n).trace
def tm (u r : ℝ) : M₂ ℝ := !![1, u * r; u, r]
def Z (u r : ℝ) (n : ℕ) : ℝ := ((tm u r)^n).trace

private lemma cayley {R : Type} [CommRing R] (T : M₂ R) :
    T^2 = T.trace • T - T.det • (1 : M₂ R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.trace_fin_two
      ] <;> ring

lemma obstruction {R : Type} [CommRing R] (T : M₂ R) (q : ℕ) :
    T.det ∣ (T^(q+1)).trace - T.trace^(q+1) := by
  induction q with
  | zero => simp
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih
    have h : T^(k+1+1) = T.trace • T^(k+1) - T.det • T^k := by
      rw [show T^(k+1+1) = T^2 * T^k by rw [← pow_add]; congr 1; omega, cayley,
        sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, pow_succ']
    refine ⟨T.trace*a - (T^k).trace, ?_⟩
    rw [h, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      pow_succ T.trace (k+1), sub_eq_iff_eq_add.mp ha]
    ring

/-- One long cycle and q disjoint n-cycles have identical coefficients below n. -/
theorem identical (u : ℝ) (n q : ℕ) (hq : 0 < q) (j : ℕ) (hj : j < n) :
    (poly u (n*q)).coeff j = ((poly u n)^q).coeff j := by
  have hdet : X ∣ (transfer u).det := by
    rw [transfer, Matrix.det_fin_two_of]
    exact ⟨1-C u*C u, by ring⟩
  have hh : X^n ∣ poly u (n*q) - (poly u n)^q := by
    unfold poly
    rw [pow_mul]
    apply dvd_trans (pow_dvd_pow_of_dvd hdet n)
    rw [← Matrix.det_pow]
    cases q with
    | zero => omega
    | succ q => exact obstruction _ _
  simpa [Polynomial.coeff_sub, sub_eq_zero] using (X_pow_dvd_iff.mp hh j hj)

theorem evaluation (u r : ℝ) (n : ℕ) : (poly u n).eval r = Z u r n := by
  have hm : (transfer u).map (evalRingHom r) = tm u r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [transfer, tm]
  unfold Z poly
  rw [← hm, ← Matrix.map_pow, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp

lemma locked (r : ℝ) (n : ℕ) : Z 0 r n = 1+r^n := by
  have h : tm 0 r ^ n = !![(1:ℝ), 0; 0, r^n] := by
    induction n with
    | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [tm, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
  rw [Z, h, Matrix.trace_fin_two]
  simp

lemma continuousZ (r : ℝ) (n : ℕ) : Continuous (fun u => Z u r n) := by
  have hc : ∀ i j, Continuous (fun u => (tm u r ^ n) i j) := by
    induction n with
    | zero => intro i j; simp only [pow_zero]; exact continuous_const
    | succ k ih =>
      intro i j
      simp_rw [pow_succ, Matrix.mul_apply]
      apply continuous_finsetSum
      intro m _
      apply (ih i m).mul
      fin_cases m <;> fin_cases j <;> simp [tm] <;> fun_prop
  simp_rw [Z, Matrix.trace_fin_two]
  exact (hc 0 0).add (hc 1 1)

def data (n : ℕ) (Q : Polynomial ℝ) : Fin n → ℝ := fun j => Q.coeff j

/-- Estimates may depend on the coupling, size and all coefficients through
degree n-1. No regularity is required of the estimator. -/
theorem lower (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (estimate : ℕ → ℝ → (Fin n → ℝ) → ℝ) (ε : ℝ)
    (long : ∀ q : ℕ, 0 < q → ∀ u ∈ Set.Ioo (0:ℝ) 1,
      |estimate q u (data n (poly u (n*q))) - Real.log (Z u r (n*q)) / (n*(q:ℝ))| ≤ ε)
    (split : ∀ q : ℕ, 0 < q → ∀ u ∈ Set.Ioo (0:ℝ) 1,
      |estimate q u (data n ((poly u n)^q)) - Real.log (Z u r n) / n| ≤ ε) :
    Real.log (1+r^n) / (2*n) ≤ ε := by
  have hr0 := hr.1
  have hn' : (0:ℝ) < n := by positivity
  have hq (q : ℕ) (hp : 0 < q) :
      Real.log (1+r^n)/n - Real.log (1+r^(n*q))/(n*(q:ℝ)) ≤ 2*ε := by
    have hl (k : ℕ) : ContinuousAt (fun u => Real.log (Z u r k)) 0 :=
      (continuousZ r k).continuousAt.log (by rw [locked]; positivity)
    have hh : ContinuousAt (fun u => Real.log (Z u r n)/n -
          Real.log (Z u r (n*q))/(n*(q:ℝ))) 0 :=
      ((hl n).div_const _).sub ((hl (n*q)).div_const _)
    have lim := hh.continuousWithinAt (s := Set.Ioi 0)
    have h := le_of_tendsto lim (b := 2*ε) (by
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)]
        with u hu
      have hs := split q hp u hu
      have hb := long q hp u hu
      have hd : data n (poly u (n*q)) = data n ((poly u n)^q) :=
        funext fun j => identical u n q hp j j.isLt
      rw [hd] at hb
      linarith [abs_le.mp hb,abs_le.mp hs])
    simp only [locked] at h
    exact h
  let C := Real.log 2 / (n:ℝ)
  have hlim : Tendsto (fun q : ℕ => Real.log (1+r^n)/(n:ℝ) - C / (q:ℝ))
      atTop (𝓝 (Real.log (1+r^n)/(n:ℝ))) := by
    simpa using (tendsto_const_nhds (x:=Real.log (1+r^n)/(n:ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat C)
  have h := le_of_tendsto hlim (b:=2*ε) (by
    filter_upwards [eventually_gt_atTop 0] with q hp
    apply le_trans _ (hq q hp)
    apply sub_le_sub_left
    unfold C
    rw [show Real.log 2 / (n:ℝ) / (q:ℝ) = Real.log 2 / (n*q) by ring]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (by linarith [show r^(n*q) ≤ 1 from pow_le_one₀ hr.1 hr.2]))
      (by positivity))
  rw [show Real.log (1+r^n) / (2*n) = Real.log (1+r^n) / n / 2 by ring]
  linarith

end IsingBounds.Cycles
