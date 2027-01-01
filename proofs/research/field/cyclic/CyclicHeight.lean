import CyclicSubLaw

/-! At a fixed endpoint, short words can be charged to an independent
cap estimate. All longer words have exponentially small one-block weight.
Summing a cone costs only the exact square-window cardinality. -/
noncomputable section
namespace IsingCyclic
open Finset IsingBand WindingBand Real Filter
open scoped Classical
variable {p : Pole.Law} {D a c ν s : ℝ} {t B : ℕ} {x : Offset}

def oneCost (D a c ν : ℝ) (t : ℕ) :=
  exp (a + (exponent D a - c*(ν*t))) * costFactor D a

theorem one_le_open (g : Batch t) : rootMass g.P 1 ≤ openBatch g := by
  unfold openBatch
  rw [rootMass_eq]
  apply sum_le_sum
  intro y _
  rw [← g.valid.line]
  apply sum_le_sum
  intro s _
  by_cases h : linear s
  · rw [ite_eq_left h]
    split
    · exact le_rfl
    · exact g.valid.nonneg _ _
  · simp [h]

theorem one_bound (g : Batch t) (H : Uniform D a c) (h : Suffix g.P D a) :
    rootMass g.P 1 ≤ (if (g.M:ℝ) < ν*t then openBatch g else 0) +
      oneCost D a c ν t * openBatch g := by
  have ho : 0 ≤ openBatch g := g.sandwich.1.trans g.sandwich.2
  split
  · exact le_add_of_le_of_nonneg (one_le_open g)
      (mul_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le) ho)
  · rename_i hr
    rw [zero_add]
    apply (H.blocks h 1).trans
    apply mul_le_mul_of_nonneg_right _ ho
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    rw [Nat.cast_one,mul_one]
    exact exp_le_exp.mpr (add_le_add le_rfl
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (not_lt.mp hr) H.1.le) _))

theorem OpenAt.one (O : OpenAt p t x) (H : Uniform D a c)
    (hs : ∀ i, Suffix (O.G i).P D a)
    (short : (∑ i, if ((O.G i).M:ℝ) < ν*t then openBatch (O.G i) else 0) ≤ s) :
    (p t).coeff x ≤ s + oneCost D a c ν t := by
  rw [O.B.law,← O.B.convolution,← O.all.by_number]
  apply (sum_le_sum (fun i (_ : i ∈ univ) => one_bound (ν := ν) _ H (hs i))).trans
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add short
    (mul_le_of_le_one_right (mul_nonneg (exp_pos _).le (exp_pos _).le) O.bound)

theorem height_tail (hc : Pole.Cone p B) (H : Uniform D a c) (O : ∀ x, OpenAt p t x)
    (hs : ∀ x i, Suffix ((O x).G i).P D a)
    (short : ∀ x, (∑ i, if (((O x).G i).M:ℝ) < ν*t then openBatch ((O x).G i) else 0) ≤ s) :
    aug (p t) ≤ (2*(B:ℝ)*t+1)^2 * (s + oneCost D a c ν t) := by
  have hsub : (p t).coeff.support ⊆ window B t := fun u hu =>
    hc t u (Finsupp.mem_support_iff.mp hu)
  rw [aug_eq,sum_subset hsub (fun u _ h => Finsupp.notMem_support_iff.mp h)]
  have h := sum_le_card_nsmul (window B t) _ _ (fun u _ => (O u).one H (hs u) (short u))
  rwa [nsmul_eq_mul,window_card] at h

theorem cost_split (D a c ν : ℝ) (t : ℕ) :
    oneCost D a c ν t = (exp (a + exponent D a)*costFactor D a)*exp (-(c*ν)*t) := by
  unfold oneCost
  rw [mul_right_comm (exp (a+_)),← exp_add]
  ring_nf

variable {κ h m δ C θ d g b : ℝ} {k : ℕ} {F : ∀ n, Dispersion n}

theorem spectrum_of_open (hκ : 0 < κ) (hmd : m ≤ d) (hdg : d < g) (hgb : g < b)
    (hb : b < 2*m) (hβ : b < m+δ) (H : Pole.Renewal m δ C θ k B p)
    (hs : OpenEndpoints p)
    (hD : ∀ᶠ n in atTop, ∀ [NeZero n], Pole.GridData m δ C p (F n))
    (hbox : ∀ᶠ n in atTop, ∀ [NeZero n], Boxes κ h m δ C k p n) :
    ∃ (s : ∀ n, Spectrum n) (l : ℕ → ℝ), ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      Result κ h m b d g (F n) (l n) (s n) :=
  spectrum_of_boxes hκ hmd hdg hgb hb hβ H (hs.sublaw H.law H.cone) hD hbox

end IsingCyclic
#print axioms IsingCyclic.one_le_open
#print axioms IsingCyclic.one_bound
#print axioms IsingCyclic.OpenAt.one
#print axioms IsingCyclic.height_tail
#print axioms IsingCyclic.cost_split
#print axioms IsingCyclic.spectrum_of_open

