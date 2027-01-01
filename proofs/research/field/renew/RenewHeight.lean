import RenewSeries

/-! Infer an exponential height moment from the estimates before the
renewal reduction: short words, suffix loss and open endpoint bounds. -/
noncomputable section
open Finset Real IsingBand WindingBand IsingCyclic Filter Topology
open scoped Classical
namespace FieldParity.Local.Renew
variable {p : Pole.Law} {a c m κ h : ℝ}
variable {D ν σ K : ℝ} {B : ℕ}

theorem weighted_square (B : ℕ) (K : ℝ) (ha : a < c) :
    Summable (fun t : ℕ => (2*(B:ℝ)*t+1)^2 * (K*rate c t) * exp (a*t)) := by
  have hs k := summable_pow_mul_exp_neg_nat_mul k (sub_pos.mpr ha)
  apply ((((hs 2).mul_left (4*(B:ℝ)^2)).add
    ((hs 1).mul_left (4*(B:ℝ)))).add (hs 0)).mul_left K |>.congr
  intro t
  rw [rate,mul_assoc _ (K*_) _,mul_assoc K,← exp_add,
    show -c*t+a*t = -(c-a)*t by ring]
  ring

def Short {t : ℕ} {x : Offset} (O : OpenAt p t x) (ν σ K : ℝ) :=
  (∑ i, if ((O.G i).M:ℝ) < ν*t then openBatch (O.G i) else 0) ≤ K * rate σ t

theorem moment_from_words (hp : Pole.Positive p) (hc : Pole.Cone p B)
    (ha : 0 < a) (hν : 0 < ν) (hσ : 0 < σ) (hK : 0 ≤ K)
    (O : ∀ t, 0 < t → ∀ x, OpenAt p t x)
    (hD : ∀ t ht x i, Suffix ((O t ht x).G i).P D a)
    (hS : ∀ t ht x, Short (O t ht x) ν σ K) :
    ∃ b : ℝ, 0 < b ∧ Pole.Moment p b := by
  obtain ⟨c,H⟩ := uniform D ha
  let b := min σ (c*ν) / 2
  have hcν := mul_pos H.1 hν
  have hb : 0 < b := by unfold b; positivity
  have h1 : b < σ := (half_lt_self (lt_min hσ hcν)).trans_le (min_le_left _ _)
  have h2 : b < c*ν := (half_lt_self (lt_min hσ hcν)).trans_le (min_le_right _ _)
  let L := exp (a+exponent D a)*costFactor D a
  have hL : 0 ≤ L := by unfold L costFactor; positivity
  refine ⟨b,hb,?_⟩
  apply Summable.of_nonneg_of_le _ _ ((weighted_square B K h1).add (weighted_square B L h2))
  · exact fun t => mul_nonneg (Pole.layer_nonneg hp t) (exp_pos _).le
  intro t
  by_cases ht : 0 < t
  · have hu := height_tail hc H (O t ht) (hD t ht) (ν:=ν) (s:=K*rate σ t) (hS t ht)
    rw [aug_eq,cost_split,mul_add] at hu
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hu (exp_pos _).le
  · have hz : t = 0 := by omega
    rw [hz,Pole.layer,hp.no_zero]
    simp only [AddMonoidAlgebra.coeff_zero,Finsupp.support_zero,sum_empty,zero_mul]
    unfold rate
    positivity

end FieldParity.Local.Renew
#print axioms FieldParity.Local.Renew.moment_from_words
