import ParityCount
noncomputable section
namespace FieldParity
open IsingCover IsingCover.Graph
open scoped Classical

variable {V E : Type*} (G : Graph V E) (a : Config V E)
  [Fintype V] [Fintype E] [DecidableEq V]

def internal (n : ℕ) (w : ℝ) := w * 2 / (2:ℝ)^n

/-- One connected component spanning the graph, with no occupied ghost edge. -/
theorem one_component (z : V) (h : ∀ x, rep G a x = rep G a z)
    (hf : ∀ x, a (.inl x) = none) :
    mass G a / ((2:ℝ)^Fintype.card V)^2 = internal (Fintype.card V) (coeff G a) := by
  have h1 : Fintype.card {r // Roots G a r} = 1 := by
    let y : {r // Roots G a r} := ⟨rep G a z,rep_rep G a z, fun x _ => hf x⟩
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨y,fun x => Subtype.ext ?_⟩
    exact x.property.1.symm.trans (h x.val)
  simp [component_weight, h1, internal]

/-- Normalization for a cycle of pieces with disjoint bond sets.
The caller supplies vertex and edge bookkeeping for one configuration. -/
theorem circle {I : Type*} [Fintype I] (n : ℕ) (w : ℝ) (size : I → ℕ) (term : I → ℝ)
    (hv : ∑ i, size i = n + Fintype.card I) (he : ∏ i, term i = w) :
    internal n w = 2 * ∏ i, internal (size i) (term i) := by
  unfold internal
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, he, Finset.prod_const,
    Finset.card_univ, Finset.prod_pow_eq_pow_sum, hv, pow_add]
  field_simp

theorem interval {I : Type*} [Fintype I] (n : ℕ) (w : ℝ) (size : I → ℕ) (term : I → ℝ)
    (hv : (∑ i, size i) + 1 = n + Fintype.card I) (he : ∏ i, term i = w) :
    internal n w = ∏ i, internal (size i) (term i) := by
  unfold internal
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, he, Finset.prod_const,
    Finset.card_univ, Finset.prod_pow_eq_pow_sum]
  have hp := congrArg (fun j => (2:ℝ)^j) hv
  rw [pow_succ, pow_add] at hp
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination w * hp

end FieldParity
#print axioms FieldParity.one_component
#print axioms FieldParity.circle
#print axioms FieldParity.interval
