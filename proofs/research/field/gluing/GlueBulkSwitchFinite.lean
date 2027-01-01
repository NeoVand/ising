import GlueSwitchZero
import LocalShell

/-! On a finite box, an arbitrary finite list of distinct valid patterns
can lose at most the total omitted mass when counting visits. -/
noncomputable section
namespace FieldParity.Local
open IsingCover Finset IsingWind.Flat
open scoped Classical

variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V]

theorem event_cut (G : Graph V E) (hk : ∀ e, 0 ≤ G.K e)
    (A : Finset V) (S : Finset I) (g : I → ConeMass.Mark V E)
    (hi : Set.InjOn g ↑S) (hv : ∀ i ∈ S, ConeMass.Valid G A (g i))
    (P : ConeMass.Mark V E → Prop) [DecidablePred P] :
    (∑ i ∈ S, if P (g i) then ConeMass.weight G (g i) else 0) ≤
      ConeMass.Chart.mass G A P := by
  let f := fun z => if P z then ConeMass.weight G z else 0
  have hsub : S.image g ⊆ univ.filter (ConeMass.Valid G A) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,hv i hi⟩
  have hf (z) : 0 ≤ f z :=
    ite_nonneg (ConeMass.weight_nonneg G hk _) le_rfl
  have ht := sum_le_sum_of_subset_of_nonneg (f:=f) hsub (fun z _ _ => hf z)
  rw [sum_image hi] at ht
  refine ht.trans_eq ?_
  simp only [f,ConeMass.Chart.mass,sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases ha : ConeMass.Valid G A z <;> by_cases hp : P z <;> simp [ha,hp]

theorem visit_cut (G : Graph V E) (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, G.h v = 0)
    {a b : V} (hm : a ≠ b) (c : V) (S : Finset I) (g : I → ConeMass.Mark V E)
    (hi : Set.InjOn g ↑S) (hv : ∀ i ∈ S, ConeMass.Valid G {a,b} (g i)) :
    let W := ∑ i ∈ S, ConeMass.weight G (g i)
    let Y := ∑ i ∈ S, if c ∈ (g i).1 then ConeMass.weight G (g i) else 0
    let P := avg G (pair c a) * avg G (pair c b)
    Y ≤ P ∧ P - Y ≤ G.covariance a b - W := by
  dsimp only
  rw [← switch_zero G hh hm]
  refine ⟨event_cut G hk _ S g hi hv (fun z => c ∈ z.1),?_⟩
  have ht := event_cut G hk _ S g hi hv (fun z => c ∉ z.1)
  have he : ConeMass.Chart.total G {a,b} = G.covariance a b := by
    rw [ConeMass.physical G hm]
    exact spin_cov G b a
  have hp : ConeMass.Chart.mass G {a,b} (fun z => c ∉ z.1) =
      G.covariance a b - ConeMass.Chart.mass G {a,b} (fun z => c ∈ z.1) := by
    rw [← he]
    simp only [ConeMass.Chart.total,ConeMass.Chart.mass,sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro z _
    by_cases hc : c ∈ z.1 <;> simp [hc]
  have hs : (∑ i ∈ S, if c ∉ (g i).1 then ConeMass.weight G (g i) else 0) =
      (∑ i ∈ S, ConeMass.weight G (g i)) -
      (∑ i ∈ S, if c ∈ (g i).1 then ConeMass.weight G (g i) else 0) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hc : c ∈ (g i).1 <;> simp [hc]
  rw [hp,hs] at ht
  linarith only [ht]

theorem moment_pair {κ h : ℝ} {Λ : Finset Cubic} (v w : Λ) :
    momentAt h (cubicK κ) (pair v.val w.val) Λ =
      avg (boxNet h (cubicK κ) Λ) (pair v w) := by
  have hu : pair v.val w.val ⊆ Λ := by
    unfold pair
    split
    · exact empty_subset _
    exact insert_subset v.property (singleton_subset_iff.mpr w.property)
  have he : (pair v.val w.val).subtype (· ∈ Λ) = pair v w := by
    ext j
    rw [mem_subtype]
    unfold pair
    simp only [Subtype.ext_iff]
    split <;> simp only [notMem_empty,mem_insert,mem_singleton,Subtype.ext_iff]
  rw [momentAt,ite_eq_left hu,he]

end FieldParity.Local
#print axioms FieldParity.Local.event_cut
#print axioms FieldParity.Local.visit_cut
#print axioms FieldParity.Local.moment_pair

