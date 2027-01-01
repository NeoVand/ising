import CyclicAtlas
import CyclicPhysical

/-! Assemble good batches, then put back every omitted term, charging
each to an open word. All losses are given in absolute physical units. -/
noncomputable section
namespace IsingCyclic
open Finset Real IsingBand WindingBand
open scoped Classical

variable {I J A : Type} [Fintype I] [Fintype J] {p : Pole.Law} {t V : ℕ} {x : Offset}
variable {D a c ε K ρ : ℝ} {G : I → Batch t} {U : J → Batch t}

def openBatch (g : Batch t) := ∑ y, openWord g.P y
def linearBatch (g : Batch t) := linearSum g.P

theorem Batch.sandwich (g : Batch t) :
    0 ≤ linearBatch g ∧ linearBatch g ≤ openBatch g :=
  ⟨sum_nonneg fun y _ => (dominate g.valid y).1, sum_le_sum fun y _ => (dominate g.valid y).2⟩

structure Regular (g : Batch t) (V : ℕ) (D a ε K ρ : ℝ) where
  R : Type
  fin : Fintype R
  W : R → ℝ
  suffix : Suffix g.P D a
  rotations : Rotation g.P
  marks : (R × Fin g.M) ≃ (Fin V × g.X)
  chart : ∀ z, Charts (W z.1) (K * whole g.P (marks z).2) ε
  many : ρ ≤ (g.M:ℝ)

attribute [instance] Regular.fin

namespace Regular
variable {g : Batch t}

def total (h : Regular g V D a ε K ρ) := ∑ r, h.W r
def localCost (D a c ε ρ : ℝ) := (ε + exp (exponent D a - c*ρ)) * costFactor D a

theorem single (h : Regular g V D a ε K ρ) (H : Uniform D a c)
    (hK : 0 ≤ K) (he : 0 ≤ ε) :
    |h.total - (V*K) * linearBatch g| ≤
      (V*K) * (localCost D a c ε ρ * openBatch g) := by
  have ht := physical H h.suffix h.rotations h.marks hK he h.chart
  rw [Fintype.card_fin] at ht
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [localCost,mul_assoc]
  have hm : c*ρ ≤ c*g.M := mul_le_mul_of_nonneg_left h.many H.1.le
  have hn : 0 ≤ openBatch g := g.sandwich.1.trans g.sandwich.2
  exact mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (exp_le_exp.mpr (sub_le_sub_left hm _)))
    (mul_nonneg (exp_pos _).le hn)

theorem all (reg : ∀ i, Regular (G i) V D a ε K ρ) (H : Uniform D a c)
    (hK : 0 ≤ K) (he : 0 ≤ ε) :
    |(∑ i, (reg i).total) - V*K * ∑ i, linearBatch (G i)| ≤
      V*K * (localCost D a c ε ρ * ∑ i, openBatch (G i)) := by
  rw [mul_sum,← sum_sub_distrib,mul_sum,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (reg i).single H hK he)

end Regular

theorem add_back {B : Book A p} (atlas : Atlas (Sum.elim G U) B x) :
    (Pole.unrooted p t).coeff x = (∑ i, linearBatch (G i)) + ∑ j, linearBatch (U j) := by
  rw [← atlas.unrooted,Fintype.sum_sum_type]
  rfl

theorem comparison {B : Book A p} (atlas : Atlas (Sum.elim G U) B x)
    (reg : ∀ i, Regular (G i) V D a ε K ρ) (H : Uniform D a c)
    (hK : 0 ≤ K) (he : 0 ≤ ε) {d bad small : ℝ}
    (raw : |d - ∑ i, (reg i).total| ≤ bad)
    (openBound : ∑ i, openBatch (G i) ≤ 1)
    (omitted : ∑ j, openBatch (U j) ≤ small) :
    |d - V*K * (Pole.unrooted p t).coeff x| ≤
      bad + V*K * (Regular.localCost D a c ε ρ + small) := by
  have hV : 0 ≤ V*K := by positivity
  have hc : 0 ≤ Regular.localCost D a c ε ρ := by unfold Regular.localCost costFactor; positivity
  have h₁ := (Regular.all reg H hK he).trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hc openBound) hV)
  have h₂ : |V*K * ∑ j, linearBatch (U j)| ≤ V*K * small := by
    rw [abs_of_nonneg (mul_nonneg hV (sum_nonneg fun j _ => (U j).sandwich.1))]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum fun j _ => (U j).sandwich.2).trans omitted) hV
  rw [add_back atlas,mul_add,← sub_sub]
  apply (abs_sub _ _).trans
  have h := (abs_sub_le d (∑ i, (reg i).total) _).trans (add_le_add raw h₁)
  exact (add_le_add h h₂).trans_eq (by ring)

end IsingCyclic
#print axioms IsingCyclic.Batch.sandwich
#print axioms IsingCyclic.Regular.single
#print axioms IsingCyclic.Regular.all
#print axioms IsingCyclic.add_back
#print axioms IsingCyclic.comparison

