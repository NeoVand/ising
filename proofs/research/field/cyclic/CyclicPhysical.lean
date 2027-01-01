import CyclicCount
import CyclicArcs

/-! Physical rings, each marked at all its M letter starts. For each such
mark the four local charts certify a relative error. The bound uses the
sum of open-word weights and is uniform under repeated cyclic patterns. -/
noncomputable section
namespace IsingCyclic
open Finset Real
open scoped Classical

/-- A local certificate for a single marked ring. K includes the internal
current product and the factor two. T is the ratio with only open letters
times the weight of the cyclic profile, all in physical units. -/
structure Charts (W T ε : ℝ) where
  V : Type
  f : Finset V → ℝ
  A : Finset V
  B : Finset V
  C : Finset V
  D : Finset V
  a : Arc V
  b : Arc V
  c : Arc V
  d : Arc V
  K : ℝ
  e : ℝ
  nonneg : 0 ≤ K
  opposite : Opposite f A B C D e
  prevA : a.Local f A B e
  prevB : b.Local f B C e
  prevC : c.Local f C D e
  prevD : d.Local f D A e
  small : 2*budget a b c d e ≤ 1
  error : 4*budget a b c d e ≤ ε
  actual : W = K * exp (2*f (A ∪ B ∪ C ∪ D))
  profile : T = K * exp (2*(a.total+b.total+c.total+d.total))

theorem Charts.bound {W T ε : ℝ} (h : Charts W T ε) : |W-T| ≤ ε*T := by
  simp only [h.actual,h.profile]
  exact (compare_weight h.opposite h.prevA h.prevB h.prevC h.prevD h.small h.nonneg).trans
    (mul_le_mul_of_nonneg_right h.error (mul_nonneg h.nonneg (exp_pos _).le))

variable {M : ℕ} [NeZero M] {X R S : Type} [Fintype X] [Fintype R] [Fintype S]
variable {P : Profile M X} {D a c ε K : ℝ} {W : R → ℝ}

omit [NeZero M] in
theorem point_sum (e : (R × Fin M) ≃ (S × X)) (W : R → ℝ) (Y : X → ℝ)
    (h : ∀ z, |W z.1 - Y (e z).2| ≤ ε * Y (e z).2) :
    |(M:ℝ) * (∑ r, W r) - (Fintype.card S:ℝ) * ∑ x, Y x| ≤
    ε * ((Fintype.card S:ℝ) * ∑ x, Y x) := by
  have hw : (M:ℝ) * (∑ r, W r) = ∑ z : R × Fin M, W z.1 := by
    rw [Fintype.sum_prod_type,mul_sum]
    simp
  have hy : (Fintype.card S:ℝ) * (∑ x, Y x) = ∑ z : R × Fin M, Y (e z).2 := by
    rw [Fintype.sum_equiv e _ (fun z => Y z.2) (fun z => rfl),Fintype.sum_prod_type]
    simp
  rw [hw,hy,← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => h z)

theorem physical (U : Uniform D a c) (H : Suffix P D a) (rotP : Rotation P)
    (e : (R × Fin M) ≃ (S × X)) (hK : 0 ≤ K) (he : 0 ≤ ε)
    (chart : ∀ z, Charts (W z.1) (K * whole P (e z).2) ε) :
    |(∑ r, W r) - ((Fintype.card S:ℝ) * K) * linearSum P| ≤
    ((Fintype.card S:ℝ) * K) * ((ε + exp (exponent D a - c*M)) *
      (costFactor D a * ∑ x, openWord P x)) := by
  let V := (Fintype.card S:ℝ)*K
  let Y := ∑ x, whole P x
  let F := exp (exponent D a - c*M)
  have hv : 0 ≤ V := by unfold V; positivity
  have hf : 0 ≤ F := (exp_pos _).le
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hm' : 0 < (M:ℝ) := lt_of_lt_of_le zero_lt_one hm
  have h : |(M:ℝ) * (∑ r, W r) - V * Y| ≤ ε * (V * Y) := by
    have k := point_sum e W (fun x => K * whole P x) (ε := ε) (fun z => (chart z).bound)
    rwa [← mul_sum,← mul_assoc] at k
  have hid : Y = M * linearSum P + failure P := by
    have k := (div_eq_iff hm'.ne').mp (rotation_identity H.valid rotP)
    rwa [add_mul,div_mul_cancel₀ _ hm'.ne',mul_comm (linearSum P)] at k
  have h₁ : |(∑ r, W r) - V * linearSum P| ≤ V * ((ε+F)*Y) := by
    have hu := U.cover H
    have hf' : |V*failure P| ≤ V*(F*Y) := by
      rw [abs_of_nonneg (mul_nonneg hv hu.1)]
      exact mul_le_mul_of_nonneg_left hu.2 hv
    apply le_trans (le_mul_of_one_le_left (abs_nonneg _) hm)
    rw [← abs_of_pos hm', ← abs_mul]
    have eq : (M:ℝ) * ((∑ r, W r) - V * linearSum P) =
        ((M:ℝ) * (∑ r, W r) - V*Y) + V*failure P := by rw [hid]; ring
    rw [eq]
    exact (abs_add_le _ _).trans ((add_le_add h hf').trans_eq (by ring))
  apply h₁.trans
  apply mul_le_mul_of_nonneg_left _ hv
  apply mul_le_mul_of_nonneg_left _ (add_nonneg he hf)
  rw [mul_sum]
  exact sum_le_sum fun x _ => H.openBound x

end IsingCyclic
#print axioms IsingCyclic.Charts.bound
#print axioms IsingCyclic.point_sum
#print axioms IsingCyclic.physical

