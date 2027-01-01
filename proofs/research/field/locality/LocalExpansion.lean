import LocalWitness
import ConeTails
noncomputable section
namespace FieldParity.Local
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open WindingBand SpinOverlap
open scoped Classical

abbrev Source (x : Cubic) := {P : Pattern // P.legal x 0}
abbrev BoundedSource (x : Cubic) (r : ℕ) :=
  {z : Source x // z.val.sites ⊆ cube r}

def boundedRead (x : Cubic) (r : ℕ) (Λ : Finset Cubic) (z : BoundedSource x r) :=
  z.val.val.readAt Λ

theorem read_inj {x : Cubic} {r : ℕ} {Λ : Finset Cubic} (hs : cube r ⊆ Λ) :
    Function.Injective (boundedRead x r Λ) :=
  fun i j he => Subtype.ext (Subtype.ext (i.val.val.faithful
    (i.property.trans hs) (j.property.trans hs) he))

noncomputable instance boundedFinite (x : Cubic) (r : ℕ) : Fintype (BoundedSource x r) :=
  Fintype.ofInjective (boundedRead x r (cube r)) (read_inj (Subset.rfl))

def partialMass (κ h : ℝ) (x : Cubic) (r : ℕ) :=
  ∑ z : BoundedSource x r, z.val.val.weight κ h

theorem partial_limit {κ h : ℝ} (hk : 0 ≤ κ) (hh : 0 ≤ h) (x : Cubic) (r : ℕ) :
    Tendsto (fun Λ => ∑ z, ConeMass.weight (boxNet h (cubicK κ) Λ) (boundedRead x r Λ z))
      atTop (𝓝 (partialMass κ h x r)) :=
  tendsto_finsetSum (s:=univ) (fun z _ => z.val.val.read_limit hk hh)

theorem finite_split {V E I : Type} [Fintype V] [Fintype E] [Fintype I] [DecidableEq V]
    (G : Graph V E) {a b : V} (hm : a ≠ b)
    (g : I → ConeMass.Mark V E) (hg : Function.Injective g) (P : ConeMass.Mark V E → Prop)
    (hv : ∀ i, ConeMass.Valid G {a,b} (g i) ∧ P (g i))
    (hs : ∀ z, ConeMass.Valid G {a,b} z → P z → ∃ i, g i = z) :
    G.covariance a b - ∑ i, ConeMass.weight G (g i) =
      ConeMass.Chart.mass G {a,b} (fun z => ¬P z) := by
  have he : ConeMass.Chart.total G {a,b} = G.covariance a b := by
    rw [ConeMass.physical G hm]
    exact spin_cov G b a
  have hp : (∑ i, ConeMass.weight G (g i)) = ConeMass.Chart.mass G {a,b} P := by
    unfold ConeMass.Chart.mass
    apply sum_bij (fun i _ => g i)
    · exact fun i _ => mem_filter.mpr ⟨mem_univ _,hv i⟩
    · exact fun _ _ _ _ h => hg h
    · intro z hz
      obtain ⟨ha,hb⟩ := (mem_filter.mp hz).2
      obtain ⟨i,rfl⟩ := hs z ha hb
      exact ⟨i,mem_univ _,rfl⟩
    · exact fun _ _ => rfl
  rw [← he,hp,sub_eq_iff_eq_add']
  simp only [ConeMass.Chart.total,ConeMass.Chart.mass,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : P i <;> simp [h]

theorem source_upper {κ h : ℝ} (hk : 0 ≤ κ) (hh : 0 ≤ h) {x : Cubic} (hx : x ≠ 0)
    (S : Finset (Source x)) :
    ∑ z ∈ S, z.val.weight κ h ≤ C h (cubicK κ) x 0 := by
  rw [← sum_attach]
  exact dominated hk hh hx (f:=fun z : S => z.val.val)
    (Subtype.val_injective.comp Subtype.val_injective) (fun z => z.val.property)

theorem Pattern.pos_weight (P : Pattern) {κ h : ℝ} (hk : 0 ≤ κ) (hh : 0 ≤ h) :
    0 ≤ P.weight κ h := by
  apply ge_of_tendsto (P.read_limit hk hh)
  filter_upwards with Λ
  exact ConeMass.weight_nonneg _ (fun _ => cubic_pos hk _ _) _


theorem partial_le {κ h : ℝ} (hk : 0 ≤ κ) (hh : 0 ≤ h) {x : Cubic} (hx : x ≠ 0) (r : ℕ) :
    partialMass κ h x r ≤ C h (cubicK κ) x 0 := by
  exact dominated hk hh hx (f:=fun z : BoundedSource x r => z.val.val)
    (Subtype.val_injective.comp Subtype.val_injective) (fun z => z.val.property)

theorem complete_sum {κ h : ℝ} (hk : 0 ≤ κ) (hh : 0 < h) {x : Cubic} (hx : x ≠ 0)
    (hs : ∀ r, C h (cubicK κ) x 0 - partialMass κ h x r ≤ 2 / (1 + cosh (2*h)^(r+2))) :
    HasSum (fun z : Source x => z.val.weight κ h) (C h (cubicK κ) x 0) := by
  rw [HasSum,Metric.tendsto_nhds]
  intro ε he
  have ht := tendsto_pow_atTop_atTop_of_one_lt (one_lt_cosh.mpr (by positivity : 2*h ≠ 0))
  have ht' : Tendsto (fun r : ℕ => 2 / (1 + cosh (2*h)^(r+2))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun r =>
      (pow_le_pow_right₀ (one_le_cosh _) (show r ≤ r+2 by omega)).trans
        (le_add_of_nonneg_left zero_le_one)) ht)
  obtain ⟨r,hr⟩ := (ht'.eventually (gt_mem_nhds he)).exists
  let e : BoundedSource x r → Source x := Subtype.val
  filter_upwards [eventually_ge_atTop (univ.image e)] with S hS
  rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (source_upper hk hh.le hx S))]
  have hle : partialMass κ h x r ≤ ∑ z ∈ S, z.val.weight κ h := by
    have hu := sum_le_sum_of_subset_of_nonneg (f:=fun z : Source x => z.val.weight κ h)
      (show univ.image e ⊆ S from hS) (fun z _ _ => z.val.pos_weight hk hh.le)
    rw [sum_image (show Function.Injective e from Subtype.val_injective).injOn] at hu
    exact hu
  exact lt_of_le_of_lt ((sub_le_sub_left hle _).trans (hs r)) hr

end FieldParity.Local
#print axioms FieldParity.Local.read_inj
#print axioms FieldParity.Local.partial_limit
#print axioms FieldParity.Local.finite_split
#print axioms FieldParity.Local.source_upper
#print axioms FieldParity.Local.Pattern.pos_weight
#print axioms FieldParity.Local.partial_le
#print axioms FieldParity.Local.complete_sum
