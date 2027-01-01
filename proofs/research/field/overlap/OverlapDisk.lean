import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A quantitative two-constants estimate on an upper half disk. -/
noncomputable section
open Metric Set Real
namespace SpinOverlap

def cap : Set ℂ := closedBall 0 1 ∩ {z | 0 ≤ z.im}

theorem cap_closed : IsClosed cap :=
  isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_im)

def H (z : ℂ) := z^2 - 2*Complex.I*z

theorem re_H (z : ℂ) : (H z).re = ‖z‖^2 + 2*z.im*(1-z.im) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [H,pow_two]
  ring

theorem boundary (z : ℂ) (hz : z ∈ frontier cap) :
    (z.im = 0 ∧ 0 ≤ (H z).re) ∨ 1 ≤ (H z).re := by
  have h := cap_closed.frontier_subset hz
  have h₁ : ‖z‖ ≤ 1 := by simpa using h.1
  have h₂ : 0 ≤ z.im := h.2
  rw [re_H]
  rcases h₂.eq_or_lt with h₂|h₂
  · exact .inl ⟨h₂.symm,by rw [←h₂]; simp⟩
  right
  have h₃ : z.im ≤ 1 := (Complex.im_le_norm z).trans h₁
  rcases h₁.eq_or_lt with h₁|h₁
  · rw [h₁]
    nlinarith
  have hmem : z ∈ ball (0:ℂ) 1 ∩ {z | 0 < z.im} := ⟨by simpa using h₁,h₂⟩
  exact False.elim (hz.2 (mem_interior.mpr
    ⟨_,inter_subset_inter ball_subset_closedBall (fun _ hm => le_of_lt hm),
      isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im),hmem⟩))

theorem disk_bound {f : ℂ → ℂ} {C M δ y : ℝ} (t : ℕ) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (hδ : 0 < δ) (hy : 0 ≤ y) (hy₁ : y ≤ 1) (hyδ : 4*(M+δ)*y ≤ δ)
    (hf : DifferentiableOn ℂ f cap)
    (hmax : ∀ z ∈ cap, ‖f z‖ ≤ C*exp (M*t))
    (hreal : ∀ z ∈ cap, z.im = 0 → ‖f z‖ ≤ C*exp (-δ*t)) :
    ‖f (y*Complex.I)‖ ≤ C*exp (-(δ/2)*t) := by
  let K : ℝ := (M+δ)*t
  have hK : 0 ≤ K := by unfold K; positivity
  let G : ℂ → ℂ := fun z => f z * Complex.exp (- (K:ℂ)*H z)
  have hG : DifferentiableOn ℂ G cap := by
    unfold G H
    exact hf.mul (by fun_prop)
  have hnorm (z : ℂ) : ‖G z‖ = ‖f z‖*exp (-K*(H z).re) := by
    simp [G,Complex.norm_exp]
  have hbd : ∀ z ∈ frontier cap, ‖G z‖ ≤ C*exp (-δ*t) := by
    intro z hz
    have hm := cap_closed.frontier_subset hz
    rw [hnorm]
    rcases boundary z hz with ⟨hz',h⟩|h
    · apply le_trans _ (hreal z hm hz')
      exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK) h))
    · refine le_trans (mul_le_mul_of_nonneg_right (hmax z hm) (exp_pos _).le) ?_
      rw [mul_assoc,←exp_add]
      apply mul_le_mul_of_nonneg_left _ hC
      apply exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left h hK
      unfold K at *
      linarith
  have hmem : (y:ℂ)*Complex.I ∈ cap := by
    exact ⟨by simpa [norm_mul,abs_of_nonneg hy] using hy₁,by simp [hy]⟩
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_closedBall.subset (inter_subset_left (t:={z : ℂ | 0 ≤ z.im})))
    (show DiffContOnCl ℂ G cap from ⟨hG,by rw [cap_closed.closure_eq]; exact hG.continuousOn⟩)
    hbd (subset_closure hmem)
  rw [hnorm,← le_div_iff₀ (exp_pos _)] at h
  refine h.trans ?_
  rw [mul_div_assoc,←exp_sub]
  apply mul_le_mul_of_nonneg_left _ hC
  apply exp_le_exp.mpr
  have hh : (H ((y:ℂ)*Complex.I)).re ≤ 2*y := by
    simp [re_H,abs_of_nonneg hy]
    nlinarith [sq_nonneg y]
  have h₁ := mul_le_mul_of_nonneg_left hh hK
  have h₂ := mul_le_mul_of_nonneg_right hyδ (Nat.cast_nonneg (α:=ℝ) t)
  unfold K at *
  linarith

end SpinOverlap
#print axioms SpinOverlap.disk_bound
