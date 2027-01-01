import Diagonal

/-! Diagonal tower viewed along a skew stack, as proposed in the second
review. Signed trace terms can cancel. Only positivity of the full trace
is supplied on this side. All pressure errors are scaled by volume. -/
open IsingDiagonal
noncomputable section
namespace IsingSkew
variable {x : Box} {e U T skew : ℝ}

/-- U is the signed trace excess at height n. T is the ordinary trace
excess at height 2n. The skew cylinder has area 2 n^2. -/
structure Data (x : Box) (e U T skew : ℝ) : Prop extends Box.Inputs x e where
  small : e ≤ 1
  isotropic : |x.diag0 - 2*x.diag1| ≤ e
  trace_pos : 0 < 1+U
  ordinary : 0 ≤ T ∧ T ≤ e
  trace1 : 2*x.V*(x.fcc-skew) = Real.log (1+U)
  trace2 : 4*x.V*(x.mid-skew) = Real.log (1+T)

theorem ratio (h : Data x e U T skew) :
    (1+U)^2 * (1-x.step0) = 1+T := by
  have hs := h.wind x.step0 (by simp)
  have hlog : (Real.log (1+U) + Real.log (1+U)) + Real.log (1-x.step0)
      = Real.log (1+T) := by
    have ht := h.step0
    unfold cost at ht
    linarith [h.trace1,h.trace2]
  have he := congrArg Real.exp hlog
  rw [Real.exp_add, Real.exp_add, Real.exp_log h.trace_pos,
    Real.exp_log (show 0 < 1-x.step0 by linarith [hs.2.1]),
    Real.exp_log (show 0 < 1+T by linarith [h.ordinary.1])] at he
  rwa [sq]

theorem sign (h : Data x e U T skew) : 0 ≤ U := by
  have hs := h.wind x.step0 (by simp)
  have hsq : 1 ≤ (1+U)^2 := by
    nlinarith only [h.ordinary.1, ratio h, mul_nonneg (sq_nonneg (1+U)) hs.1]
  nlinarith only [hsq,h.trace_pos]

theorem quadratic (h : Data x e U T skew) :
    U^2 ≤ 4*e ∧ |2*U-x.step0| ≤ 8*e := by
  obtain ⟨a,b,c⟩ := h.wind x.step0 (by simp)
  have hb : 2*U+U^2 ≤ 2*(x.step0+T) := by
    nlinarith only [ratio h, mul_nonneg (show 0 ≤ 2*U+U^2 by
      linarith [sign h,sq_nonneg U]) (show 0 ≤ 1/2-x.step0 by linarith)]
  have hu : U ≤ x.step0+T := by linarith [sq_nonneg U]
  have hg : U^2 ≤ 4*e := by
    have ht : T^2 ≤ e := by nlinarith [h.ordinary.1,h.ordinary.2,h.small]
    nlinarith only [sq_nonneg (x.step0-T),c,ht,
      pow_le_pow_left₀ (sign h) hu 2]
  have hh := mul_le_mul_of_nonneg_right hb a
  have ht := mul_nonneg (show 0 ≤ 2*U+U^2 by linarith [sign h,sq_nonneg U]) a
  refine ⟨hg,abs_le.mpr ⟨?_,?_⟩⟩
  · nlinarith only [ratio h,ht,hg,h.ordinary.1,Box.nonneg h.toInputs]
  · nlinarith only [ratio h,hh,c,sq_nonneg U,h.ordinary.2,Box.nonneg h.toInputs,
      mul_le_mul_of_nonneg_right b h.ordinary.1]


theorem signed_amplitude (h : Data x e U T skew) :
    |4*x.V*(x.fcc-x.bulk)-3*U| ≤ 25*e := by
  have ht := Box.tower h.toInputs
  unfold Box.diag at ht
  obtain ⟨a,b⟩ := abs_le.mp ht
  obtain ⟨c,d⟩ := abs_le.mp h.isotropic
  obtain ⟨f,g⟩ := abs_le.mp h.lift0
  obtain ⟨i,j⟩ := abs_le.mp (quadratic h).2
  rw [abs_le]
  constructor <;> linarith [Box.nonneg h.toInputs]

theorem skew_cylinder (h : Data x e U T skew) :
    |4*x.V*(skew-x.bulk)-U| ≤ 33*e := by
  obtain ⟨a,b⟩ := abs_le.mp (signed_amplitude h)
  have u := Real.log_le_sub_one_of_pos h.trace_pos
  have l := Real.log_le_sub_one_of_pos (inv_pos.mpr h.trace_pos)
  rw [Real.log_inv] at l
  have t := mul_le_mul_of_nonneg_right l h.trace_pos.le
  rw [sub_mul,inv_mul_cancel₀ h.trace_pos.ne'] at t
  have p := mul_le_mul_of_nonneg_right u (sign h)
  rw [abs_le]
  constructor <;> linarith [h.trace1,(quadratic h).1,Box.nonneg h.toInputs]

end IsingSkew
#print axioms IsingSkew.ratio
#print axioms IsingSkew.sign
#print axioms IsingSkew.quadratic
#print axioms IsingSkew.signed_amplitude
#print axioms IsingSkew.skew_cylinder

