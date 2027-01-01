import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Finite cuts without parametrizations or an area formula

For a compact support with a sequence of covers of bounded total
radius, a distance level in any positive interval can be chosen to hit
the support only finitely many times. This elementary slicing argument
uses the integrated multiplicity of the radial intervals and Fatou.
-/

noncomputable section
open Metric MeasureTheory Set Filter
open scoped Classical ENNReal Topology
namespace IsingCost

variable {T : Type*} [MetricSpace T]

structure Nets (S : Set T) where
  r : ℕ → ℝ
  F : ℕ → Finset T
  K : ℝ
  pos : ∀ n, 0 < r n
  limit : Tendsto r atTop (𝓝 0)
  bound : ∀ n, (F n).card * r n ≤ K
  cover : ∀ n, ∀ x ∈ S, ∃ y ∈ F n, dist x y ≤ r n

namespace Nets
variable {S : Set T} (N : Nets S)

def strip (x : T) (n : ℕ) (y : T) := Set.Icc (dist x y-N.r n) (dist x y+N.r n)

def multiplicity (x : T) (n : ℕ) (a : ℝ) : ℝ≥0∞ :=
  ∑ y ∈ N.F n, (N.strip x n y).indicator 1 a

theorem mult_measurable (x : T) (n : ℕ) : Measurable (N.multiplicity x n) := by
  apply Finset.measurable_fun_sum
  intro y _
  exact measurable_one.indicator measurableSet_Icc

theorem mult_integral (x : T) (n : ℕ) :
    ∫⁻ a, N.multiplicity x n a ≤ ENNReal.ofReal (2*N.K) := by
  unfold multiplicity
  rw [lintegral_finsetSum (f:=fun y => (N.strip x n y).indicator 1) _ (fun _ _ => measurable_one.indicator measurableSet_Icc)]
  simp only [strip,lintegral_indicator_one measurableSet_Icc,Real.volume_Icc]
  have he (y : T) : dist x y + N.r n - (dist x y-N.r n) = 2*N.r n := by ring
  simp_rw [he]
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith [N.bound n])

theorem mult_lower {x : T} {a : ℝ} {J : Finset T}
    (hJ : ∀ y ∈ J, y ∈ S ∧ dist x y = a) :
    ∀ᶠ n in atTop, (J.card : ℝ≥0∞) ≤ N.multiplicity x n a := by
  have hsep : ∀ᶠ n in atTop, ∀ y ∈ J, ∀ z ∈ J, y ≠ z → 2*N.r n < dist y z := by
    apply J.eventually_all.mpr
    intro y _
    apply J.eventually_all.mpr
    intro z _
    by_cases he : y=z
    · exact Eventually.of_forall fun _ h => False.elim (h he)
    filter_upwards [N.limit.eventually (gt_mem_nhds (half_pos (dist_pos.mpr he)))] with n hn
    exact fun _ => by linarith
  filter_upwards [hsep] with n hn
  have hx (i : J) : ∃ y ∈ N.F n, dist i.1 y ≤ N.r n :=
    N.cover n i.1 (hJ i.1 i.2).1
  choose f hf hd using hx
  have hi : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    by_contra h
    have hu := hn i.1 i.2 j.1 j.2 h
    have h₁ := hd i
    rw [he] at h₁
    linarith [hd j,dist_triangle_right i.1 j.1 (f j)]
  have hh (i : J) : a ∈ N.strip x n (f i) := by
    have h := abs_dist_sub_le i.1 (f i) x
    rw [dist_comm _ x,dist_comm _ x,(hJ i.1 i.2).2] at h
    obtain ⟨l,u⟩ := abs_le.mp (h.trans (hd i))
    exact ⟨by linarith,by linarith⟩
  let B := (N.F n).filter fun y => a ∈ N.strip x n y
  let g : J → B := fun i => ⟨f i,Finset.mem_filter.mpr ⟨hf i,hh i⟩⟩
  have hg : Function.Injective g := fun _ _ h => hi (congrArg Subtype.val h)
  have hcard : J.card ≤ B.card := Finset.card_le_card_of_injective hg
  have he : N.multiplicity x n a = B.card := by
    simp only [multiplicity,Set.indicator,Pi.one_apply,← Finset.sum_filter]
    simp [B]
  rw [he]
  exact_mod_cast hcard

include N in
theorem finite_slice (x : T) {u v : ℝ} (huv : u < v) :
    ∃ a ∈ Set.Icc u v, {y ∈ S | dist x y = a}.Finite := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2*N.K/(v-u))
  have hgt := (div_lt_iff₀ (by linarith : 0 < v-u)).mp hM
  by_contra! h
  have hl : (Set.Icc u v).indicator (fun _ => (M:ℝ≥0∞)) ≤
      fun a => liminf (fun n => N.multiplicity x n a) atTop := by
    intro a
    by_cases ha : a ∈ Set.Icc u v
    · rw [indicator_of_mem ha]
      have hi : {y ∈ S | dist x y = a}.Infinite := h a ha
      obtain ⟨J,hJ,hk⟩ := hi.exists_subset_card_eq M
      rw [← hk]
      exact le_liminf_of_le (h:=N.mult_lower (J:=J) fun y hy => hJ hy)
    · rw [indicator_of_notMem ha]
      exact zero_le
  have hI := (lintegral_mono (μ:=volume) hl).trans
    (lintegral_liminf_le (f:=N.multiplicity x) (N.mult_measurable x))
  have hU : liminf (fun n => ∫⁻ a, N.multiplicity x n a) atTop ≤ ENNReal.ofReal (2*N.K) := by
    refine liminf_le_of_le (h:=?_)
    intro b hb
    obtain ⟨n,hn⟩ := hb.exists
    exact hn.trans (N.mult_integral x n)
  have hh := hI.trans hU
  rw [lintegral_indicator_const measurableSet_Icc,Real.volume_Icc,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)] at hh
  have hk := (mul_nonneg (Nat.cast_nonneg (N.F 0).card) (N.pos 0).le).trans (N.bound 0)
  exact (not_lt_of_ge hh) ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hgt)

end Nets
end IsingCost

namespace IsingCost.Nets
open Metric
variable {T : Type*} [MetricSpace T] {S : Set T} (N : Nets S)

include N in
/-- Peel off a finite cover by small balls in order. Distinct closed
cells meet on the chosen radial levels and hence at only finitely many
points of the support. -/
theorem cells (hs : IsCompact S) {a : ℝ} (ha : 0 < a) :
    ∃ (M : ℕ) (Q : Fin M → Set T),
      S ⊆ ⋃ i, Q i ∧ (∀ i, Q i ⊆ S) ∧ (∀ i, IsCompact (Q i)) ∧
      (∀ i, ∀ x ∈ Q i, ∀ y ∈ Q i, dist x y ≤ a) ∧
      ∀ i j, i ≠ j → (Q i ∩ Q j).Finite := by
  obtain ⟨F,hF⟩ := hs.elim_finite_subcover (fun x : T => ball x (a/4))
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (by linarith)⟩)
  let I := Fin (Fintype.card F)
  let c := fun i : I => ((Fintype.equivFin F).symm i).1
  choose r hr hfin using fun i => N.finite_slice (c i) (show a/4 < a/2 by linarith)
  let Q := fun i : I => S ∩ {y | dist (c i) y ≤ r i} ∩
    ⋂ j : I, ⋂ _ : j < i, {y | r j ≤ dist (c j) y}
  have hq (i : I) (x : T) : x ∈ Q i ↔
      (x ∈ S ∧ dist (c i) x ≤ r i) ∧ ∀ j < i, r j ≤ dist (c j) x := by simp [Q]
  have hpair (i j : I) (hij : i < j) : (Q i ∩ Q j).Finite := by
    refine (hfin i).subset ?_
    intro y hy
    have hi := ((hq i y).mp hy.1).1
    have hj := ((hq j y).mp hy.2).2 i hij
    exact ⟨hi.1,le_antisymm hi.2 hj⟩
  refine ⟨_,Q,?_,fun i _ h => h.1.1,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,hb⟩ := mem_iUnion₂.mp (hF hy)
    let i := (Fintype.equivFin F) ⟨x,hx⟩
    have hx' : c i = x := by simp [c,i]
    have h₁ : dist (c i) y < r i := by
      rw [hx',dist_comm]
      exact (mem_ball.mp hb).trans_le (hr i).1
    let B := Finset.univ.filter fun j => dist (c j) y < r j
    have he : B.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁⟩⟩
    refine mem_iUnion.mpr ⟨B.min' he,(hq _ y).mpr ⟨⟨hy,
      (Finset.mem_filter.mp (B.min'_mem he)).2.le⟩,?_⟩⟩
    intro j hj
    exact le_of_not_gt fun h => hj.not_ge (B.min'_le j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  · intro i
    exact (hs.inter_right (isClosed_le (continuous_const.dist continuous_id) continuous_const)).inter_right
      (isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_const.dist continuous_id))
  · intro i x hx y hy
    linarith [dist_triangle_left x y (c i),((hq i x).mp hx).1.2,((hq i y).mp hy).1.2,(hr i).2]
  · intro i j hne
    rcases hne.lt_or_gt with h|h
    · exact hpair i j h
    · rw [inter_comm]
      exact hpair j i h

end IsingCost.Nets

namespace IsingCost
variable {T : Type*} [MetricSpace T]

private theorem avoid_finite [CompactSpace T] {x : T} {F : Set T} (hf : F.Finite)
    (h : ∀ y ∈ F, y ∉ connectedComponent x) :
    ∃ U : Set T, IsClopen U ∧ x ∈ U ∧ ∀ y ∈ U, y ∉ F := by
  induction F, hf using Set.Finite.induction_on with
  | empty => exact ⟨univ,isClopen_univ,mem_univ _,by simp⟩
  | @insert y F _ _ ih =>
    obtain ⟨U,hu,hx,hn⟩ := ih (fun z hz => h z (mem_insert_of_mem _ hz))
    have hy := h y (mem_insert y F)
    rw [connectedComponent_eq_iInter_isClopen,mem_iInter] at hy
    push Not at hy
    obtain ⟨V,hv⟩ := hy
    refine ⟨U ∩ V.1,hu.inter V.2.1,⟨hx,V.2.2⟩,?_⟩
    rintro z ⟨hz,hw⟩ (rfl|he)
    · exact hv hw
    · exact hn _ hz he

/-- If a connected arm reaches outside the cell, its starting component
in the closed cell contains a port. -/
theorem touches {K L U : Set T} (hk : IsCompact K) (hl : IsClosed L)
    (hf : (K ∩ L).Finite) (hu : IsPreconnected U) (hsub : U ⊆ K ∪ L)
    {x : T} (hx : x ∈ K) (hxu : x ∈ U) (hex : ∃ y ∈ U, y ∉ K) :
    ∃ y ∈ K ∩ L, y ∈ connectedComponentIn K x := by
  by_contra! hn
  let := isCompact_iff_compactSpace.mp hk
  let B : Set K := Subtype.val ⁻¹' (K ∩ L)
  have hb : B.Finite := hf.preimage Subtype.val_injective.injOn
  have h (y : K) (hy : y ∈ B) : y ∉ connectedComponent (⟨x,hx⟩ : K) := by
    intro h'
    apply hn y.1 hy
    rw [connectedComponentIn_eq_image hx]
    exact ⟨y,h',rfl⟩
  obtain ⟨W,hw,hxw,hw'⟩ := avoid_finite hb h
  let A := Subtype.val '' W
  let C := (Subtype.val '' Wᶜ) ∪ L
  have hA : IsClosed A := (hw.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hC : IsClosed C := ((hw.compl.isClosed.isCompact.image continuous_subtype_val).isClosed).union hl
  have hc : U ⊆ A ∪ C := by
    intro p hp
    rcases hsub hp with he|he
    · by_cases h' : (⟨p,he⟩ : K) ∈ W
      · exact .inl ⟨_,h',rfl⟩
      · exact .inr (.inl ⟨⟨p,he⟩,h',rfl⟩)
    · exact .inr (.inr he)
  obtain ⟨y,hy,hyn⟩ := hex
  have hyl := (hsub hy).resolve_left hyn
  have hne₁ : (U ∩ A).Nonempty := ⟨x,hxu,_,hxw,rfl⟩
  have hne₂ : (U ∩ C).Nonempty := ⟨y,hy,.inr hyl⟩
  obtain ⟨_,_,⟨z,hz,rfl⟩,hz'⟩ := isPreconnected_closed_iff.mp hu _ _ hA hC hc hne₁ hne₂
  rcases hz' with ⟨v,hv,hvz⟩|he
  · exact hv ((Subtype.ext hvz : v=z).symm ▸ hz)
  · exact hw' z hz ⟨z.2,he⟩

namespace Nets
variable {S : Set T} (N : Nets S)

include N in
/-- There is a finite cover by compact connected pieces of arbitrarily
small diameter, meeting only at finitely many points. -/
theorem components (hs : IsCompact S) {a : ℝ} (ha : 0 < a)
    (harm : ∀ x ∈ S, ∃ U ⊆ S, IsPreconnected U ∧ x ∈ U ∧ ∃ y ∈ U, a < dist x y) :
    ∃ F : Finset (Set T), S ⊆ ⋃ P ∈ F, P ∧
      (∀ P ∈ F, P ⊆ S ∧ IsCompact P ∧ IsConnected P ∧ ∀ x ∈ P, ∀ y ∈ P, dist x y ≤ a) ∧
      ∀ P ∈ F, ∀ R ∈ F, P ≠ R → (P ∩ R).Finite := by
  obtain ⟨M,Q,hcov,hsub,hcomp,hdiam,hpair⟩ := N.cells hs ha
  let L := fun i => ⋃ j ∈ ({i}ᶜ : Set (Fin M)), Q j
  have hL (i : Fin M) : IsClosed (L i) :=
    (Set.toFinite _).isClosed_biUnion fun j _ => (hcomp j).isClosed
  have hf (i : Fin M) : (Q i ∩ L i).Finite := by
    unfold L
    rw [inter_iUnion₂]
    exact (Set.toFinite _).biUnion fun j hj => hpair _ _ (Ne.symm hj)
  let R := ⋃ i, connectedComponentIn (Q i) '' (Q i ∩ L i)
  have hr : R.Finite := Set.finite_iUnion fun i => (hf i).image _
  have rep (P : Set T) (hP : P ∈ hr.toFinset) :
      ∃ i, ∃ x ∈ Q i, P = connectedComponentIn (Q i) x := by
    obtain ⟨i,x,hx,he⟩ := mem_iUnion.mp (hr.mem_toFinset.mp hP)
    exact ⟨i,x,hx.1,he.symm⟩
  refine ⟨hr.toFinset,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov hx)
    obtain ⟨U,hu,hconn,hxu,y,hy,hxy⟩ := harm x hx
    have hh : U ⊆ Q i ∪ L i := by
      intro z hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp (hcov (hu hz))
      by_cases he : j = i
      · exact .inl (he ▸ hj)
      exact .inr (mem_iUnion₂.mpr ⟨j,he,hj⟩)
    have hy' : y ∉ Q i := fun h => hxy.not_ge (hdiam i _ hi _ h)
    obtain ⟨z,hz,hzx⟩ := touches (hcomp i) (hL i) (hf i) hconn hh hi hxu ⟨y,hy,hy'⟩
    refine mem_iUnion₂.mpr ⟨connectedComponentIn (Q i) z,
      hr.mem_toFinset.mpr (mem_iUnion.mpr ⟨i,z,hz,rfl⟩),?_⟩
    rw [← connectedComponentIn_eq hzx,connectedComponentIn_eq_image hi]
    exact ⟨_,mem_connectedComponent,rfl⟩
  · intro P hP
    obtain ⟨i,x,hx,rfl⟩ := rep P hP
    have hi := connectedComponentIn_subset (Q i) x
    refine ⟨hi.trans (hsub i),?_,⟨?_,isPreconnected_connectedComponentIn⟩,
      fun _ hu _ hv => hdiam i _ (hi hu) _ (hi hv)⟩
    · let := isCompact_iff_compactSpace.mp (hcomp i)
      rw [connectedComponentIn_eq_image hx]
      exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
    · rw [connectedComponentIn_eq_image hx]
      exact ⟨x,_,mem_connectedComponent,rfl⟩
  · intro P hP R hR hn
    obtain ⟨i,x,_,rfl⟩ := rep P hP
    obtain ⟨j,y,_,rfl⟩ := rep R hR
    by_cases he : i=j
    · subst j
      apply Set.finite_empty.subset
      rintro z ⟨hx,hy⟩
      exact False.elim (hn ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm))
    exact (hpair i j he).subset (inter_subset_inter (connectedComponentIn_subset _ _)
      (connectedComponentIn_subset _ _))

end Nets
end IsingCost

#print axioms IsingCost.Nets.mult_integral
#print axioms IsingCost.Nets.mult_lower
#print axioms IsingCost.Nets.finite_slice
#print axioms IsingCost.Nets.cells
#print axioms IsingCost.touches
#print axioms IsingCost.Nets.components
