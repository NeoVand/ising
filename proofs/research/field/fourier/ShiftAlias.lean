import ShiftRepresentatives

/-! Exact finite aliasing and the exponential quadrature alternative
from §S5. Aggregate errors may lose a fixed power of n. -/
noncomputable section
open Finset IsingBand Real
namespace WindingBand
variable {n : ℕ} [NeZero n] {ε : ℝ}

def transform (e : Grid n) (B : Finset Offset) (a : Offset → ℝ) (q : Mom n) : ℂ :=
  ∑ z ∈ B, e q (residue n z) * (a z : ℂ)

def synthesis (e : Grid n) (f : Mom n → ℂ) (w : Mom n) : ℂ :=
  ∑ q, e q (-w) * f q

def folded (B : Finset Offset) (a : Offset → ℝ) (w : Mom n) : ℝ :=
  ∑ z ∈ B, if residue n z = w then a z else 0

theorem dual_sum (e : Grid n) (w v : Mom n) :
    (∑ q, e q (-w) * e q v) = if v = w then (n:ℂ)^2 else 0 := by
  have hh (x : Mom n) : (∑ q, e q x) = ∑ ψ : AddChar (Mom n) ℂ, ψ x :=
    e.sum_comp (fun ψ => ψ x)
  simp only [← AddChar.map_add_eq_mul,hh,AddChar.sum_apply_eq_ite,neg_add_eq_zero]
  simp [Mom,sq,eq_comm]

theorem alias_sum (e : Grid n) (B : Finset Offset) (a : Offset → ℝ) (w : Mom n) :
    synthesis e (transform e B a) w = (n:ℂ)^2 * (folded B a w : ℂ) := by
  simp only [synthesis,transform,mul_sum,←mul_assoc]
  rw [sum_comm,folded,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_mul,dual_sum]
  split <;> simp

theorem alias_bound (B : Finset Offset) (a : Offset → ℝ) (w : Mom n)
    (he : 0 ≤ ε) (hs : ∀ z, z ∉ B → a z = 0) (hf : ∀ z ∈ B, Far n z → |a z| ≤ ε) :
    |a (representative w) - folded B a w| ≤ B.card * ε := by
  have h : (∑ z ∈ B, if z = representative w then a z else 0) = a (representative w) := by
    rw [sum_ite_eq']
    split
    · rfl
    · next hz => exact (hs _ hz).symm
  conv_lhs => arg 1; lhs; rw [← h]
  rw [folded,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro z hz
  by_cases hu : z = representative w
  · simpa [hu,representative_mod] using he
  by_cases hw : residue n z = w
  · simpa [hu,hw] using hf z hz (far_alias w z hw hu)
  · simpa [hu,hw] using he

theorem synthesis_bound (e : Grid n) (f : Mom n → ℂ) (L : Mom n → ℝ) (w : Mom n)
    (hg : ∀ q, ‖f q - (L q:ℂ)‖ ≤ ε) :
    ‖synthesis e f w - trig e L w‖ ≤ (n:ℝ)^2*ε := by
  simp only [synthesis,trig,← sum_sub_distrib,← mul_sub]
  refine (norm_sum_le _ _).trans ?_
  have h (q : Mom n) : ‖e q (-w) * (f q - L q)‖ ≤ ε := by
    rw [norm_mul,AddChar.norm_apply,one_mul]
    exact hg _
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  simp [Mom,sq]

theorem weighted_grid (e : Grid n) (B : Finset Offset) (a : Offset → ℝ) (L : Mom n → ℝ)
    (he : 0 ≤ ε) (hs : ∀ z, z ∉ B → a z = 0) (hf : ∀ z ∈ B, Far n z → |a z| ≤ ε)
    (hg : ∀ q, ‖transform e B a q - (L q:ℂ)‖ ≤ ε) (w : Mom n) :
    ‖(((n:ℝ)^2*a (representative w) : ℝ) : ℂ) - trig e L w‖ ≤
      (n:ℝ)^2*(B.card+1)*ε := by
  have h := synthesis_bound e _ L w hg
  rw [alias_sum] at h
  have hi : ‖(((n:ℝ)^2*a (representative w) : ℝ) : ℂ) - (n:ℂ)^2 * (folded B a w : ℂ)‖ ≤
      (n:ℝ)^2*(B.card*ε) := by
    rw [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,←mul_sub,
      norm_mul,norm_pow,Complex.norm_natCast,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (alias_bound B a w he hs hf) (sq_nonneg _)
  have ht := dist_triangle ((((n:ℝ)^2*a (representative w) : ℝ) : ℂ))
    ((n:ℂ)^2 * (folded B a w : ℂ)) (trig e L w)
  simp only [dist_eq_norm] at ht
  refine (ht.trans (add_le_add hi h)).trans ?_
  exact le_of_eq (by ring)

end WindingBand
#print axioms WindingBand.dual_sum
#print axioms WindingBand.alias_sum
#print axioms WindingBand.alias_bound
#print axioms WindingBand.synthesis_bound
#print axioms WindingBand.weighted_grid
