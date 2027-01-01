import PoleCore
/-! Exact finite convolution algebra of the Taylor coefficients at 0.
No convergence of an infinite convolution sum is needed here. -/
noncomputable section
open Finset Filter Topology
namespace Pole

def jet (F : ℂ → ℂ) (k : ℕ) := iteratedDeriv k F 0 / (k.factorial:ℂ)

variable {F G : ℂ → ℂ}

@[simp] theorem jet_zero (F : ℂ → ℂ) : jet F 0 = F 0 := by simp [jet]

theorem jet_mul (hf : AnalyticAt ℂ F 0) (hg : AnalyticAt ℂ G 0) (k : ℕ) :
    jet (F*G) k = ∑ j ∈ range (k+1), jet F j * jet G (k-j) := by
  simp only [jet,iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,sum_div]
  refine sum_congr rfl fun j hj => ?_
  have hle := Nat.le_of_lt_succ (mem_range.mp hj)
  have he : (k.factorial:ℂ) = (k.choose j:ℂ) * (j.factorial:ℂ) * ((k-j).factorial:ℂ) :=
    by exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hle).symm
  have hc : (k.choose j:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hle).ne'
  have hj' : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hjk : ((k-j).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k-j)
  rw [he]
  field_simp

theorem jet_truncate (hf : AnalyticAt ℂ F 0) (h0 : F 0 = 0) (hg : AnalyticAt ℂ G 0)
    {k t : ℕ} (hkt : k < t) : jet (F^t * G) k = 0 := by
  induction t generalizing k with
  | zero => omega
  | succ t ih =>
    rw [pow_succ',mul_assoc,jet_mul hf ((hf.pow t).mul hg)]
    apply sum_eq_zero
    intro j hj
    have hle := mem_range.mp hj
    by_cases h : j = 0
    · simp [h,h0]
    · rw [ih (k:=k-j) (by omega),mul_zero]

def partialLog (F : ℂ → ℂ) (t : ℕ) (z : ℂ) :=
  ∑ j ∈ range t, F z ^ (j+1) / ((j+1:ℕ):ℂ)

theorem jet_partial (hf : AnalyticAt ℂ F 0) (k t : ℕ) :
    jet (partialLog F t) k =
      ∑ j ∈ range t, jet (F^(j+1)) k / ((j+1:ℕ):ℂ) := by
  have h (j : ℕ) (_ : j ∈ range t) :
      ContDiffAt ℂ k (fun z => F z ^ (j+1) / ((j+1:ℕ):ℂ)) 0 := by
    have ht : AnalyticAt ℂ (fun z => F z ^ (j+1) / ((j+1:ℕ):ℂ)) 0 :=
      (hf.pow (j+1)).div analyticAt_const (by exact_mod_cast Nat.succ_ne_zero j)
    exact ht.contDiffAt
  unfold partialLog
  rw [jet,iteratedDeriv_fun_sum h,sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_div_const,jet,div_right_comm]
  rfl

theorem partial_analytic (hf : AnalyticAt ℂ F 0) (t : ℕ) :
    AnalyticAt ℂ (partialLog F t) 0 := by
  induction t with
  | zero => unfold partialLog; simpa using (analyticAt_const (𝕜:=ℂ) (v:=(0:ℂ)) (x:=(0:ℂ)))
  | succ j ih =>
    have he : partialLog F (j+1) = partialLog F j + (F^(j+1)) /
        (fun _ => ((j+1:ℕ):ℂ)) := by ext z; simp [partialLog,sum_range_succ]
    rw [he]
    exact ih.add ((hf.pow _).div analyticAt_const (by exact_mod_cast Nat.succ_ne_zero j))

end Pole
#print axioms Pole.jet_zero
#print axioms Pole.jet_mul
#print axioms Pole.jet_truncate
#print axioms Pole.jet_partial
#print axioms Pole.partial_analytic
