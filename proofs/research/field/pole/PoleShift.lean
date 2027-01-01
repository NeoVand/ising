import PoleSplit
import PoleAngular

/-! From analytic input on single blocks to momentum estimates of the
cyclic amplitude. Each momentum may use its own contour. -/
noncomputable section
open Metric Real IsingBand WindingBand
namespace Pole

structure Active (G : ℂ → ℂ) (r : ℂ) (R C : ℝ) : Prop where
  inside : r ∈ ball (0:ℂ) R
  root : G r = 0
  simple : deriv G r ≠ 0
  unique : ∀ z ∈ closedBall (0:ℂ) R, G z = 0 → z = r
  outer : ∀ z ∈ sphere (0:ℂ) R, ‖quot G z - kernel r z‖ ≤ C/R

structure Inactive (G : ℂ → ℂ) (R C : ℝ) : Prop where
  free : ∀ z ∈ closedBall (0:ℂ) R, G z ≠ 0
  outer : ∀ z ∈ sphere (0:ℂ) R, ‖quot G z‖ ≤ C/R

variable {n t B : ℕ} {p : Law} {m δ C R : ℝ}

theorem cauchy_rate (hC : 0 ≤ C) (hR : exp δ ≤ R) (k : ℕ) :
    C/R/R^k ≤ C * rate δ (k+1) := by
  have hr : 0 < R := (exp_pos _).trans_le hR
  have h : C/R/R^k = C/R^(k+1) := by rw [pow_succ]; field_simp
  rw [h,rate,neg_mul,exp_neg,mul_comm δ,exp_nat_mul,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hC (by positivity)
    (pow_le_pow_left₀ (exp_pos _).le hR _)

theorem scaled_root (m ω : ℝ) (t : ℕ) :
    (rate m t:ℂ) * ((exp (ω-m):ℝ):ℂ)⁻¹^t = (rate ω t:ℂ) := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul,rate,rate,
    ← exp_neg,← exp_nat_mul,← exp_add]
  congr 2
  ring

variable [NeZero n] {D : Dispersion n} {q : Mom n}

def Branch (p : Law) (D : Dispersion n) (q : Mom n) (m δ C : ℝ) : Prop :=
  ∃ (F : ℂ → ℂ) (R : ℝ), exp δ ≤ R ∧ AnalyticOnNhd ℂ F (closedBall 0 R) ∧
    F 0 = 0 ∧ (∀ j, eval q (p j) = jet F j) ∧
    (if q ∈ D.Q then Active (1-F) (exp (D.ω q - m)) R C else Inactive (1-F) R C)

theorem Branch.bound (h : Branch p D q m δ C) (hc : Cone p B) (hC : 0 ≤ C)
    (ht : 0 < t) (ht' : t ≤ 2*n) :
    ‖transform (physicalGrid n) (window (2*B) n) (amplitude p m t) q -
      (D.principal t q:ℂ)‖ ≤ C * rate (m+δ) t := by
  obtain ⟨F,R,hR,hF,h0,hp,h⟩ := h
  have hr := (exp_pos _).trans_le hR
  have hG : AnalyticOnNhd ℂ (1-F) (closedBall 0 R) :=
    fun z hz => analyticAt_const.sub (hF z hz)
  have h1 : (1-F) 0 = 1 := by simp [h0]
  cases t with
  | zero => omega
  | succ k =>
    rw [identify m _ _ (hc.supported ht') (hF _ (mem_closedBall_self hr.le)) h0 hp,
      Dispersion.principal,combine_rate,mul_left_comm C]
    have aux := cauchy_rate hC hR k
    by_cases hq : q ∈ D.Q
    · rw [ite_eq_left hq] at h ⊢
      rw [← scaled_root m (D.ω q),← mul_sub,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg (rate_pos _ _).le]
      exact mul_le_mul_of_nonneg_left ((on_grid hr hG h1 h.inside h.root h.simple
        h.unique h.outer k).trans aux) (rate_pos _ _).le
    · rw [ite_eq_right hq] at h ⊢
      rw [Complex.ofReal_zero,sub_zero,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg (rate_pos _ _).le]
      exact mul_le_mul_of_nonneg_left ((off_grid hr hG h1 h.free h.outer k).trans aux)
        (rate_pos _ _).le

end Pole
#print axioms Pole.cauchy_rate
#print axioms Pole.scaled_root
#print axioms Pole.Branch.bound
