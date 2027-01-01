import FieldBand

/-! Selection rule and spin fraction inequalities for finite spectral data. -/
noncomputable section
open Real Finset
namespace SpinVisibility

theorem invisible {ι : Type} [Fintype ι] (u : Equiv.Perm ι)
    (v w : ι → ℝ) (hv : ∀ i, v (u i) = v i) (hw : ∀ i, w (u i) = -w i) :
    ∑ i, v i * w i = 0 := by
  have he := Equiv.sum_comp u (fun i => v i * w i)
  simp only [hv,hw,mul_neg,sum_neg_distrib] at he
  linarith

theorem commutes {ι : Type} [Fintype ι] (u : Equiv.Perm ι)
    (T : ι → ι → ℝ) (w : ι → ℝ)
    (hT : ∀ i j, T (u i) (u j) = T i j)
    (hw : ∀ i, w (u i) = -w i) (i : ι) :
    ∑ j, T (u i) j * w j = -(∑ j, T i j * w j) := by
  rw [← Equiv.sum_comp u (fun j => T (u i) j * w j)]
  simp only [hT,hw,mul_neg,sum_neg_distrib]

variable {ι : Type} (s : Finset ι) (f r : ι → ℝ)

def share (a b q : ℝ) (t : ℕ) :=
  a / (a + b*q^t + ∑ i ∈ s, f i*(r i)^t)

theorem window {a b q z : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ z)
    (hn : ∑ i ∈ s, f i = 1-a-b) (t : ℕ) :
    a/(a+b*q^t+(1-a-b)*z^t) ≤ share s f r a b q t ∧
    share s f r a b q t ≤ a/(a+b*q^t) := by
  have hl : 0 ≤ ∑ i ∈ s, f i*r i^t :=
    sum_nonneg fun i hi => mul_nonneg (hf i hi) (pow_nonneg (hr i hi).1 _)
  have hu : (∑ i ∈ s, f i*r i^t) ≤ (1-a-b)*z^t := by
    rw [← hn, sum_mul]
    exact sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr i hi).1 (hr i hi).2 _) (hf i hi)
  exact ⟨div_le_div_of_nonneg_left ha.le (by positivity) (add_le_add_right hu _),
    div_le_div_of_nonneg_left ha.le (by positivity) (le_add_of_nonneg_right hl)⟩

end SpinVisibility
#print axioms SpinVisibility.invisible
#print axioms SpinVisibility.commutes
#print axioms SpinVisibility.window
