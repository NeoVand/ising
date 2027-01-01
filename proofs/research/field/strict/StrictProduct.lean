import StrictJump
import MassFourier

/-! The one-site heat equation yields a two-sided bound with the full
neighbor sum on both sides. This allows the two routes around a square
to improve the elementary single-path estimate. -/
open Finset Spin IsingBand Filter
noncomputable section
namespace DiagonalStrict
variable {p u z : ℝ} {T : Type} [DecidableEq T]

def jump (p u z : ℝ) := 9/10 * lead p u z

theorem heat_compare (hr : Regime p u z) {k l : ℕ} (hk : k ≤ l) (hl : l ≤ 6) :
    let f := fun (j : ℕ) => z*(1+u)^j/(1+z*(1+u)^j)
    jump p u z * ((l:ℝ) - (k:ℝ)) ≤ f l - f k ∧
    f l - f k ≤ δ p u z * ((l:ℝ) - (k:ℝ)) := by
  induction l, hk using Nat.le_induction with
  | base => simp
  | succ m h ih =>
    have hv := upper_heat hr m (by omega)
    have hu := lower_heat hr m (by omega)
    have hi := ih (by omega)
    dsimp only [jump] at *
    rw [Nat.cast_succ]
    constructor <;> linarith only [hv,hu,hi]

theorem two_residuals (G : Net T) (hr : Regime p u z) (i : T) :
    Monotone (heat G u z i - jump p u z • degreeF G i) ∧
    Monotone ((1:Fn T) + δ p u z • degreeF G i - heat G u z i) := by
  have hall {A B : Finset T} (h : A ⊆ B) :
      jump p u z * (degreeF G i B - degreeF G i A) ≤ heat G u z i B - heat G u z i A ∧
      heat G u z i B - heat G u z i A ≤ δ p u z * (degreeF G i B - degreeF G i A) := by
    have hc : #(G.adj i ∩ A) ≤ #(G.adj i ∩ B) :=
      card_le_card (inter_subset_inter (Subset.refl _) h)
    have hk : #(G.adj i ∩ B) ≤ 6 := (card_le_card inter_subset_left).trans (G.degree _)
    simpa only [degreeF_apply,heat,odds] using heat_compare hr hc hk
  constructor <;> intro A B h <;>
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply] <;>
    linarith only [hall h]

theorem finite_compare (G : Net T) (hr : Regime p u z) {s : Finset T}
    {o i : T} (ho : o ≠ i) (hi : i ∈ s) :
    let X := fun j => cov s (gas G u z) (single o) (single j)
    jump p u z * (∑ j ∈ G.adj i, X j) ≤ X i ∧
      X i ≤ δ p u z * (∑ j ∈ G.adj i, X j) := by
  let C := covRow s (gas G u z) (single o)
  have hu := hr.interaction.le
  have hz := hr.occupied
  have h1 : C 1 = 0 := by
    change cov s _ _ 1 = 0
    rw [cov,mul_one,mean_one G hu hz,mul_one,sub_self]
  have he : C (heat G u z i) = C (single i) := by
    change cov s _ _ (heat G u z i) = cov s _ _ (single i)
    have ha := heat_identity G hu hz hi (1 : Fn T) (fun _ _ => rfl)
    simp only [one_mul] at ha
    unfold cov mean
    rw [ha,heat_identity G hu hz hi (single o) (by intro A _; simp [single,hit,ho])]
  have hf0 : (0 : Fn T) ≤ single o := by
    intro A; change 0 ≤ hit {o} A; unfold hit; split <;> norm_num
  have ok (f : Fn T) (hm : Monotone f) (hp : 0 ≤ f ∅) : 0 ≤ C f := by
    exact sub_nonneg.mpr (box_fkg G hu hz (Subset.refl s) (mono_hit _) hm
      hf0 (fun A => hp.trans (hm (empty_subset _))))
  obtain ⟨lo,up⟩ := two_residuals G hr i
  have h0 : 0 ≤ heat G u z i ∅ := by
    unfold heat
    have h := odds_pos G hu hz i ∅
    positivity
  have h2 : heat G u z i ∅ ≤ 1 := by
    have h := odds_pos G hu hz i ∅
    rw [heat,div_le_iff₀ (by positivity)]
    linarith
  have hb := ok _ lo (by simp [degreeF_apply,h0])
  have ha := ok _ up (by simp [degreeF_apply,h2])
  rw [map_sub,he,map_smul,smul_eq_mul,degreeF,map_sum] at hb
  rw [map_sub,map_add,h1,zero_add,he,map_smul,smul_eq_mul,degreeF,map_sum] at ha
  exact ⟨sub_nonneg.mp hb,sub_nonneg.mp ha⟩

theorem bulk_compare (G : Net T) (hr : Regime p u z) {o i : T} (ho : o ≠ i) :
    jump p u z * (∑ j ∈ G.adj i, bulkCov G u z o j) ≤ bulkCov G u z o i ∧
      bulkCov G u z o i ≤ δ p u z * (∑ j ∈ G.adj i, bulkCov G u z o j) := by
  have h := bulk_cov_limit G hr.interaction.le hr.occupied o
  have ht := tendsto_finsetSum (G.adj i) fun j _ => h j
  constructor
  · refine le_of_tendsto_of_tendsto (ht.const_mul _) (h i) ?_
    filter_upwards [eventually_ge_atTop ({i} : Finset T)] with s hs
    exact (finite_compare G hr ho (singleton_subset_iff.mp hs)).1
  refine le_of_tendsto_of_tendsto (h i) (ht.const_mul _) ?_
  filter_upwards [eventually_ge_atTop ({i} : Finset T)] with s hs
  exact (finite_compare G hr ho (singleton_subset_iff.mp hs)).2

end DiagonalStrict
#print axioms DiagonalStrict.heat_compare
#print axioms DiagonalStrict.two_residuals
#print axioms DiagonalStrict.finite_compare
#print axioms DiagonalStrict.bulk_compare
