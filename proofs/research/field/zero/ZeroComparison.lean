import ZeroPenalty
import CloseCompareFactor
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open WindingBand IsingBand FieldGlue.Box
variable {κ h h' r l l' : ℝ} {n : ℕ} [NeZero n] {e e' : Grid n} {S T : Spectrum n}

theorem mode_cost (D : Data κ h e l S) (i : S.Mode) (hi : i ∈ S.modes) (t : ℕ) :
    S.val i ^ t ≤ 4 * WindingBand.deficit κ h t (0 : Mom n) := by
  rw [D.at_zero]
  by_cases hc : drop (S.trace t) (S.trace (2*t)) ≤ 1/4
  · have hs : S.val i ^ t ≤ S.trace t :=
      single_le_sum (f:=fun j => S.val j ^ t) (fun j hj => pow_nonneg (S.nonneg j hj) _) hi
    linarith only [hs,small_trace (S.trace_nonneg t) (D.trace_doubling t) hc le_rfl,S.trace_nonneg t]
  linarith only [not_le.mp hc,pow_le_one₀ (S.nonneg i hi) (D.le_one i hi) (n:=t)]

theorem mode_ceiling (D : Data κ h e l S) (hr : ∀ i ∈ S.modes, S.val i ≤ r) (t : ℕ) :
    WindingBand.deficit κ h t (0 : Mom n) ≤ 2*S.modes.card * r^t := by
  rw [D.at_zero,mul_assoc]
  apply (expense (S.trace_nonneg _) (S.trace_nonneg _)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa [Spectrum.trace] using (sum_le_sum (s:=S.modes) (fun i hi =>
    pow_le_pow_left₀ (S.nonneg i hi) (hr i hi) t))

theorem gap_convert (D : Data κ h e l S) (F : Data κ h' e' l' T)
    {q K : ℝ} (hq : 0 < q) (hK : 0 ≤ K)
    (hf : ∀ᶠ t : ℕ in atTop, WindingBand.deficit κ h' t (0 : Mom n) ≤
      K * (q^t * WindingBand.deficit κ h t (0 : Mom n)))
    (hr : 0 ≤ r) (hs : ∀ i ∈ S.modes, S.val i ≤ r) (j : T.Mode) (hj : j ∈ T.modes) :
    T.val j ≤ q*r := by
  by_contra! hc
  obtain ⟨b,hb,hb'⟩ := exists_between hc
  apply hb'.not_ge
  apply root_test (K:=4*K*(2*S.modes.card)) ((mul_nonneg hq.le hr).trans_lt hb)
  filter_upwards [hf] with t ht
  apply (mode_cost F j hj t).trans
  have hv := ht.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mode_ceiling D hs t) (pow_nonneg hq.le _)) hK)
  apply (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 4)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg hq.le hr) hb.le t) (by positivity : 0 ≤ 4*K*(2*(S.modes.card:ℝ))))
  rw [mul_pow]
  exact le_of_eq (by ring)

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.mode_cost
#print axioms FieldParity.Local.Zero.mode_ceiling
#print axioms FieldParity.Local.Zero.gap_convert
