import CostRate
import CostSlices
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Obtaining band exits from Hausdorff proximity of occupied supports

A finite cover of the limiting support has compact connected pieces meeting
only at finitely many ports. Each sufficiently close occupied support with
long arms supplies the hypotheses of the deterministic band lemma. The
probability patches and their margins are fixed before the mesh is chosen.
-/

open Metric IsingCover Finset
open scoped Classical
noncomputable section
namespace IsingCost

variable {T V E I : Type*} [MetricSpace T]

/-- An elementary compactness collar. -/
theorem collar {P R : Set T} (hp : IsCompact P) (hr : IsClosed R) {u : ℝ} (hu : 0 < u) :
    ∃ δ > 0, ∀ x ∈ thickening δ P, ∀ y ∈ thickening δ R, dist x y ≤ δ →
      ∃ t ∈ P ∩ R, dist x t < u := by
  let K := P ∩ (thickening (u/2) (P ∩ R))ᶜ
  have hK : IsCompact K := hp.inter_right isOpen_thickening.isClosed_compl
  have hKR : K ⊆ Rᶜ := by
    rintro x ⟨hx,hn⟩ h
    exact hn (mem_thickening_iff.mpr ⟨x,⟨hx,h⟩,by simp; linarith⟩)
  obtain ⟨b,hb,hsub⟩ := hK.exists_thickening_subset_open hr.isOpen_compl hKR
  let δ := min (u/2) (b/4)
  have h₁ : δ ≤ u/2 := min_le_left _ _
  have h₂ : δ ≤ b/4 := min_le_right _ _
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro x hx y hy hxy
  obtain ⟨z,hz,hxz⟩ := mem_thickening_iff.mp hx
  obtain ⟨w,hw,hyw⟩ := mem_thickening_iff.mp hy
  have ht : z ∈ thickening (u/2) (P ∩ R) := by
    by_contra hn
    have hw' : w ∈ thickening b K := by
      refine mem_thickening_iff.mpr ⟨z,⟨hz,hn⟩,?_⟩
      rw [dist_comm y w] at hyw
      rw [dist_comm x y] at hxy
      linarith [dist_triangle4 w y x z]
    exact hsub hw' hw
  obtain ⟨t,hk,ht'⟩ := mem_thickening_iff.mp ht
  exact ⟨t,hk,by linarith [dist_triangle x z t]⟩

def Adj (G : Graph V E) (σ : Mask E) (x y : V) :=
  ∃ e, σ e = true ∧ ((G.src e=x ∧ G.dst e=y) ∨ (G.src e=y ∧ G.dst e=x))

theorem first_exit {G : Graph V E} {σ : Mask E} {a b : V} (hp : G.Linked σ a b)
    {I : Spin V} (ha : I a = true) (hb : I b ≠ true) :
    ∃ x y, I x = true ∧ I y ≠ true ∧ G.Linked (σ ⊓ G.onDis I) a x ∧ Adj G σ x y := by
  by_contra hn
  let τ := σ ⊓ G.onDis I
  let R := fun x => I x = true ∧ G.Linked τ a x
  have step (x y : V) (h : Adj G σ x y) (p : R x) : R y := by
    have hy : I y = true := by
      by_contra k
      exact hn ⟨x,y,p.1,k,p.2,h⟩
    refine ⟨hy,?_⟩
    obtain ⟨_,q⟩ := p.2
    obtain ⟨e,he,hx⟩ := h
    have ht : τ e = true := by
      rcases hx with ⟨hs,hd⟩ | ⟨hs,hd⟩ <;> simp [τ,Graph.onDis,he,hs,hd,p.1,hy]
    have hw := Graph.Walk.edge (G:=G) (f:=Graph.untwisted E) e ht
    rcases hx with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨_,q.join hw⟩
    · exact ⟨_,q.join hw.rev⟩
  let g : Spin V := fun x => decide (R x)
  have hcut : G.Cut (Graph.untwisted E) σ g := by
    intro e he
    have h : R (G.src e) ↔ R (G.dst e) :=
      ⟨step _ _ ⟨e,he,.inl ⟨rfl,rfl⟩⟩,step _ _ ⟨e,he,.inr ⟨rfl,rfl⟩⟩⟩
    simp [g,h,Graph.untwisted]
  have htr : G.Cut (Graph.untwisted E) σ (fun _ => false) := fun _ _ => rfl
  obtain ⟨_,p⟩ := hp
  have he := p.cut_value hcut
  have ha' : g a = true := decide_eq_true (show R a from ⟨ha,_,.nil a⟩)
  have hb' : g b = false := decide_eq_false (show ¬ R b from fun h => hb h.1)
  rw [← p.cut_value htr,ha',hb'] at he
  contradiction

/-- The support is observed on an occupied subgraph. Every limiting point
is approximated by a vertex on a long arm. All observed edges lie nearby. -/
structure Tracks (G : Graph V E) (z : V → T) (S : Set T) (r δ : ℝ)
    (ω : Mask E) (σ : Mask E) : Prop where
  sub : σ ≤ ω
  near : ∀ e, σ e = true →
    z (G.src e) ∈ thickening δ S ∧ z (G.dst e) ∈ thickening δ S
  arm : ∀ x ∈ S, ∃ a b, dist (z a) x < δ ∧ r ≤ dist (z a) (z b) ∧ G.Linked σ a b

def Tiny (G : Graph V E) (z : V → T) (δ : ℝ) :=
  ∀ e, dist (z (G.src e)) (z (G.dst e)) ≤ δ

namespace Plan

variable (W : Plan T)

def core (z : V → T) (δ : ℝ) : Spin V := fun x => decide (z x ∈ thickening δ W.P)

def radial (z : V → T) (x : V) := dist W.p (z x)

/-- The left and right descriptions of a port are determined by a
point in the overlap of compact pieces. -/
structure Located (S R : Set T) (r : ℝ) : Prop where
  compact : IsCompact W.P
  remainder : IsClosed R
  sub : W.P ⊆ S
  cover : S ⊆ W.P ∪ R
  small : dist W.p W.q < r
  diam : ∀ x ∈ W.P, ∀ y ∈ W.P, dist x y ≤ dist W.p W.q
  port : ∀ t ∈ W.P ∩ R, dist W.p t ∈ W.ports

variable {W} {S R : Set T} {r δ : ℝ} {G : Graph V E} {z : V → T} {ω σ : Mask E}

theorem Located.margin (h : W.Located S R r) :
    ∃ δ > 0, δ ≤ W.u ∧ 2*δ + dist W.p W.q < r ∧
    ∀ x ∈ thickening δ W.P, ∀ y ∈ thickening δ R, dist x y ≤ δ →
      ∃ t ∈ W.P ∩ R, dist x t < W.u := by
  obtain ⟨b,hb,hc⟩ := collar h.compact h.remainder W.upos
  let δ := min (min b W.u) ((r-dist W.p W.q)/4)
  have h₁ : δ ≤ b := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : δ ≤ W.u := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : δ ≤ (r-dist W.p W.q)/4 := min_le_right _ _
  have ht := sub_pos.mpr h.small
  have hp := W.upos
  refine ⟨δ,by unfold δ; positivity,h₂,by linarith,?_⟩
  intro x hx y hy he
  exact hc x (thickening_mono h₁ _ hx) y (thickening_mono h₁ _ hy) (he.trans h₁)

structure Margin (W : Plan T) (R : Set T) (r δ : ℝ) : Prop where
  pos : 0 < δ
  width : δ ≤ W.u
  small : 2*δ + dist W.p W.q < r
  near : ∀ x ∈ thickening δ W.P, ∀ y ∈ thickening δ R, dist x y ≤ δ →
      ∃ t ∈ W.P ∩ R, dist x t < W.u

theorem margin_exists (h : W.Located S R r) : ∃ δ, W.Margin R r δ := by
  obtain ⟨a,b,c,d,e⟩ := h.margin
  exact ⟨a,b,c,d,e⟩

theorem exits (hl : W.Located S R r) (hm : W.Margin R r δ)
    (hs : Tracks G z S r δ ω σ) (ht : Tiny G z δ) :
    Bands.Exits G W.P W.p W.ports (W.radial z) W.u (ω ⊓ G.onDis (W.core z δ)) := by
  intro x hx
  obtain ⟨a,b,ha,hb,p⟩ := hs.arm x (hl.sub hx)
  have h₁ : W.core z δ a = true := decide_eq_true (mem_thickening_iff.mpr ⟨x,hx,ha⟩)
  have h₂ : W.core z δ b ≠ true := by
    intro h
    have h' : z b ∈ thickening δ W.P := of_decide_eq_true h
    obtain ⟨y,hy,hd⟩ := mem_thickening_iff.mp h'
    rw [dist_comm (z b) y] at hd
    linarith [dist_triangle4 (z a) x y (z b),hm.small,hl.diam x hx y hy]
  obtain ⟨i,j,hi,hj,hlk,e,he,hij⟩ := first_exit p h₁ h₂
  have had : dist (z i) (z j) ≤ δ ∧ z j ∈ thickening δ S := by
    rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨ht e,(hs.near e he).2⟩
    · exact ⟨by rw [dist_comm]; exact ht e,(hs.near e he).1⟩
  have hR : z j ∈ thickening δ R := by
    obtain ⟨y,hy,hd⟩ := mem_thickening_iff.mp had.2
    rcases hl.cover hy with h|h
    · exact False.elim (hj (decide_eq_true (mem_thickening_iff.mpr ⟨_,h,hd⟩)))
    exact mem_thickening_iff.mpr ⟨_,h,hd⟩
  obtain ⟨t,ht',hclose⟩ := hm.near (z i) (of_decide_eq_true hi) (z j) hR had.1
  refine ⟨_,hl.port t ht',a,i,?_,?_,G.linked_mono _ _ (inf_le_inf hs.sub le_rfl) hlk⟩
  · unfold radial
    rw [dist_comm W.p (z a),dist_comm W.p x]
    exact (abs_dist_sub_le _ _ _).trans (ha.le.trans hm.width)
  · unfold radial
    rw [dist_comm W.p (z i),dist_comm W.p t]
    exact (abs_dist_sub_le _ _ _).trans hclose.le

theorem radial_steps (hm : W.Margin R r δ) (ht : Tiny G z δ) :
    Bands.SmallSteps G (G.onDis (W.core z δ)) (W.radial z) W.u := by
  intro e _
  unfold radial
  rw [dist_comm W.p (z _),dist_comm W.p (z _)]
  exact (abs_dist_sub_le _ _ _).trans ((ht e).trans hm.width)


theorem Margin.shrink {b : ℝ} (h : W.Margin R r b) (hp : 0 < δ) (hs : δ ≤ b) :
    W.Margin R r δ :=
  ⟨hp,hs.trans h.width,by linarith [h.small],fun x hx y hy he =>
    h.near x (thickening_mono hs _ hx) y (thickening_mono hs _ hy) (he.trans hs)⟩

theorem one_piece {P : Set T} (hc : IsCompact P) (hn : IsConnected P)
    {a : ℝ} (ha : ∀ x ∈ P, ∀ y ∈ P, dist x y ≤ a)
    (hr : a < r) (hR : IsClosed R) (hf : (P ∩ R).Finite)
    (hs : P ⊆ S) (hcov : S ⊆ P ∪ R) {ε : ℝ} (he : 0 < ε) :
    ∃ W : Plan T, W.P = P ∧ W.ε = ε ∧ dist W.p W.q ≤ a ∧ W.Located S R r := by
  obtain ⟨⟨p,q⟩,⟨hp,hq⟩,hm⟩ := (hc.prod hc).exists_isMaxOn (hn.1.prod hn.1)
    (show ContinuousOn (fun t : T × T => dist t.1 t.2) (P ×ˢ P) from
      (continuous_fst.dist continuous_snd).continuousOn)
  let F := (hf.image (dist p)).toFinset
  have hex : ∃ W : Plan T, W.P = P ∧ W.p = p ∧ W.q = q ∧ W.ports = F ∧ W.ε = ε := by
    by_cases h : p = q
    · let b := ε / (4*F.card+1)
      have hb : 0 < b := by unfold b; positivity
      have hb' : 4*F.card*b < ε := by
        have heq : (4*F.card+1)*b = ε := by unfold b; field_simp
        linarith
      exact ⟨⟨P,p,q,F,0,b,b/8,ε,hn.2,hp,hq,hb,by positivity,by linarith,
        by simp [h],by simpa using hb'⟩,rfl,rfl,rfl,rfl,rfl⟩
    exact exists_plan hn.2 hp hq h F he
  obtain ⟨W,hP,hp',hq',hf',he'⟩ := hex
  refine ⟨W,hP,he',by rw [hp',hq']; exact ha _ hp _ hq,?_⟩
  constructor
  · rwa [hP]
  · exact hR
  · rwa [hP]
  · rwa [hP]
  · rw [hp',hq']
    exact (ha _ hp _ hq).trans_lt hr
  · rw [hP,hp',hq']
    exact fun x hx y hy => hm (show (x,y) ∈ P ×ˢ P from ⟨hx,hy⟩)
  · rw [hP,hp',hf']
    exact fun t ht => (hf.image (dist p)).mem_toFinset.mpr ⟨t,ht,rfl⟩

structure Partition {I : Type*} (W : I → Plan T) (S : Set T) (R : I → Set T)
    (a r δ : ℝ) : Prop where
  cover : ∀ x ∈ S, ∃ i, x ∈ (W i).P
  size : ∀ i, dist (W i).p (W i).q ≤ a
  located : ∀ i, (W i).Located S (R i) r
  other : ∀ i j, i ≠ j → (W j).P ⊆ R i
  pos : 0 < δ
  margin : ∀ i, (W i).Margin (R i) r δ

/-- All choices of cells, ports, test bands and margins are fixed using
the limiting support alone. The joint loss can be arbitrarily small. -/
theorem partition (N : Nets S) (hs : IsCompact S) {a ε : ℝ} (ha : 0 < a)
    (hr : a < r) (he : 0 < ε)
    (harm : ∀ x ∈ S, ∃ U ⊆ S, IsPreconnected U ∧ x ∈ U ∧ ∃ y ∈ U, a < dist x y) :
    ∃ (F : Finset (Set T)) (W : F → Plan T) (R : F → Set T) (δ : ℝ),
      Partition W S R a r δ ∧ (∑ i, (W i).ε) < ε := by
  obtain ⟨F,hcov,hp,hd⟩ := N.components hs ha harm
  let R := fun i : F => ⋃ j ∈ ({i}ᶜ : Set F), (j : Set T)
  let b := ε/(Fintype.card F + 1)
  have hb : 0 < b := by unfold b; positivity
  have hone (i : F) : ∃ W : Plan T, W.P = i.1 ∧ W.ε = b ∧ dist W.p W.q ≤ a ∧
      W.Located S (R i) r := by
    have hc : IsClosed (R i) := (Set.toFinite _).isClosed_biUnion
      (fun j _ => (hp _ j.2).2.1.isClosed)
    have hf : (i.1 ∩ R i).Finite := by
      unfold R
      rw [Set.inter_iUnion₂]
      refine (Set.toFinite _).biUnion fun j hj => hd i.1 i.2 j.1 j.2 ?_
      exact fun h => hj (Subtype.ext h.symm)
    have ht : S ⊆ i.1 ∪ R i := by
      intro x hx
      obtain ⟨P,hP,hxP⟩ := Set.mem_iUnion₂.mp (hcov hx)
      let j : F := ⟨P,hP⟩
      by_cases hij : j=i
      · exact .inl (hij ▸ (show x ∈ j.1 from hxP))
      exact .inr (Set.mem_iUnion₂.mpr ⟨j,hij,hxP⟩)
    obtain ⟨hsub,hc',hn,ha'⟩ := hp _ i.2
    exact one_piece hc' hn ha' hr hc hf hsub ht hb
  choose W hP hε hD hL using hone
  choose d hδ using fun i => margin_exists (hL i)
  have hl (A : Finset F) : ∃ δ > 0, ∀ i ∈ A, δ ≤ d i := by
    induction A using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert i A _ ih =>
      obtain ⟨δ,h₁,h₂⟩ := ih
      refine ⟨min δ (d i),lt_min h₁ (hδ i).pos,fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl|hj
      · exact min_le_right _ _
      exact (min_le_left _ _).trans (h₂ j hj)
  obtain ⟨δ,h₁,h₂⟩ := hl univ
  refine ⟨F,W,R,δ,⟨?_,hD,hL,?_,h₁,fun i => (hδ i).shrink h₁ (h₂ i (mem_univ _))⟩,?_⟩
  · intro x hx
    obtain ⟨P,hp,hxP⟩ := Set.mem_iUnion₂.mp (hcov hx)
    exact ⟨⟨P,hp⟩,by rw [hP]; exact hxP⟩
  · intro i j h
    rw [hP]
    exact fun x hx => Set.mem_iUnion₂.mpr ⟨j,Ne.symm h,hx⟩
  · simp only [hε,sum_const,card_univ,nsmul_eq_mul]
    have h : ((Fintype.card F:ℝ)+1)*b = ε := by unfold b; field_simp
    linarith

variable {W : I → Plan T} {R : I → Set T} {a : ℝ}

/-- The deterministic vertex patch on which a retained test depends. -/
def BandPatch (W : I → Plan T) (δ : ℝ) (k : Label I) (x : T) :=
  x ∈ thickening δ (W k.1).P ∧
  Bands.lo (W k.1).h (W k.1).u k.2 - (W k.1).u ≤ dist (W k.1).p x ∧
  dist (W k.1).p x ≤ Bands.hi (W k.1).h (W k.1).u k.2 + (W k.1).u

theorem Partition.apart [Fintype I] (h : Partition W S R a r δ)
    {i j : Label I} (hi : i ∈ labels W) (hne : i ≠ j)
    {x y : T} (hx : BandPatch W δ i x) (hy : BandPatch W δ j y) :
    δ < dist x y := by
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,l⟩
  dsimp only [BandPatch] at hx hy
  by_cases he : i=j
  · subst j
    have hkl : k ≠ l := fun h => hne (by rw [h])
    have h₁ := (h.margin i).width
    have h₂ := h.pos
    rcases hkl.lt_or_gt with hu|hu
    · have ht := Bands.separated (W i).hpos.le hu hx.2.2 hy.2.1
      linarith [dist_triangle (W i).p x y]
    · have ht := Bands.separated (W i).hpos.le hu hy.2.2 hx.2.1
      linarith [dist_triangle (W i).p y x,dist_comm x y]
  by_contra! hd
  have hR : y ∈ thickening δ (R i) := by
    obtain ⟨z,hz,hz'⟩ := mem_thickening_iff.mp hy.1
    exact mem_thickening_iff.mpr ⟨z,h.other i j he hz,hz'⟩
  obtain ⟨t,ht,hxt⟩ := (h.margin i).near x hx.1 y hR hd
  have hk : Bands.Safe (W i).h (W i).ports k := (mem_filter.mp (mem_sigma.mp hi).2).2
  have hh := hk _ ((h.located i).port t ht)
  obtain ⟨_,h₁,h₂⟩ := hx
  unfold Bands.lo at h₁
  unfold Bands.hi at h₂
  rcases hh with h'|h' <;>
    linarith [dist_triangle (W i).p x t,dist_triangle (W i).p t x,dist_comm x t]

theorem Partition.good (h : Partition W S R a r δ)
    (hs : Tracks G z S r δ ω σ) (ht : Tiny G z δ) :
    Good W G (fun i => (W i).radial z) (fun i => G.onDis ((W i).core z δ)) ω :=
  fun i => ⟨radial_steps (h.margin i) ht,exits (h.located i) (h.margin i) hs ht⟩

end Plan
end IsingCost

#print axioms IsingCost.collar
#print axioms IsingCost.first_exit
#print axioms IsingCost.Plan.exits
#print axioms IsingCost.Plan.one_piece
#print axioms IsingCost.Plan.partition
#print axioms IsingCost.Plan.Partition.apart
#print axioms IsingCost.Plan.Partition.good
