import CostPeriod
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.IntermediateValue

/-!
# Strict gain for supports away from shortest loops

A short polygon with nonzero prescribed residue has period exactly
minimizing and all active pieces lie close to one minimizing segment.
A protruding point forces extra diameter among *inactive* pieces by
the intermediate value property. No additional collection of estimates
on top of those already used for the total diameter is needed.
-/

noncomputable section
open Metric Finset
open scoped Classical
namespace IsingCost

variable {A : Type*} [NormedAddCommGroup A] [ProperSpace A]

/-- Positive systole implies finitely many periods in every bounded ball. -/
theorem finite_periods {Λ : AddSubgroup A} {m : ℝ} (hm : 0 < m)
    (hs : ∀ t : Λ, t ≠ 0 → m ≤ ‖(t:A)‖) (R : ℝ) :
    {t : Λ | ‖(t:A)‖ ≤ R}.Finite := by
  obtain ⟨F,hF,hcov⟩ := Metric.totallyBounded_iff.mp (isCompact_closedBall (0:A) R).totallyBounded
    (m/2) (by linarith)
  let T := fun x : A => {t : Λ | dist (t:A) x < m / 2}
  have hT (x : A) : (T x).Subsingleton := by
    intro u hu v hv
    change dist (u:A) x < m/2 at hu
    change dist (v:A) x < m/2 at hv
    by_contra hn
    have h := hs (u-v) (sub_ne_zero.mpr hn)
    rw [AddSubgroup.coe_sub,← dist_eq_norm] at h
    rw [dist_comm (v:A) x] at hv
    linarith [dist_triangle (u:A) x (v:A)]
  refine (hF.biUnion fun x _ => (hT x).finite).subset ?_
  intro t ht
  have hh : (t:A) ∈ closedBall (0:A) R := by simpa using ht
  obtain ⟨x,hx,h⟩ := Set.mem_iUnion₂.mp (hcov hh)
  exact Set.mem_iUnion₂.mpr ⟨x,hx,h⟩

variable [NormedSpace ℝ A] [StrictConvexSpace ℝ A]

/-- A small excess of the sum of two lengths forces an intermediate
point into the prescribed tube. No differentiability or curvature input. -/
theorem detour_gap (t : A) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η : ℝ, 0 < η ∧ ∀ z : A, ‖z‖+‖t-z‖ ≤ ‖t‖+η →
      z ∈ thickening ρ (segment ℝ (0:A) t) := by
  let B := closedBall (0:A) (‖t‖+1) ∩ (thickening ρ (segment ℝ (0:A) t))ᶜ
  have hc : IsCompact B := (isCompact_closedBall _ _).inter_right isOpen_thickening.isClosed_compl
  let f := fun z : A => ‖z‖ + ‖t-z‖
  have hf : Continuous f := continuous_norm.add ((continuous_const.sub continuous_id).norm)
  have hgap : ∃ b : ℝ, 0 < b ∧ ∀ z ∈ B, ‖t‖+b ≤ f z := by
    rcases B.eq_empty_or_nonempty with he|hne
    · exact ⟨1,zero_lt_one,by simp [he]⟩
    obtain ⟨w,hw,hl⟩ := hc.exists_isMinOn hne hf.continuousOn
    have hlt : ‖t‖ < f w := by
      have hle : ‖t‖ ≤ f w := by
        simpa [f] using norm_add_le w (t-w)
      refine lt_of_le_of_ne hle ?_
      intro he
      have hseg : w ∈ segment ℝ (0:A) t := by
        rw [mem_segment_iff_wbtw,← dist_add_dist_eq_iff,dist_zero_left,
          dist_comm w t,dist_eq_norm,dist_zero_left]
        exact he.symm
      exact hw.2 (mem_thickening_iff.mpr ⟨w,hseg,by simpa using hρ⟩)
    refine ⟨f w-‖t‖,by linarith,fun z hz => ?_⟩
    linarith [show f w ≤ f z from hl hz]
  obtain ⟨b,hb,hh⟩ := hgap
  refine ⟨min 1 (b/2),by positivity,?_⟩
  intro z hz
  by_contra hn
  have hball : z ∈ closedBall (0:A) (‖t‖+1) := by
    rw [mem_closedBall,dist_zero_right]
    linarith [min_le_left (1:ℝ) (b/2),norm_nonneg (t-z)]
  have hk := hh z ⟨hball,hn⟩
  dsimp [f] at hk
  linarith [min_le_right (1:ℝ) (b/2)]

theorem uniform_gap {Λ : AddSubgroup A} {m L ρ : ℝ}
    (hm : 0 < m) (hs : ∀ t : Λ, t ≠ 0 → m ≤ ‖(t:A)‖)
    (hρ : 0 < ρ) (P : Λ → Prop) (hL : ∀ t, P t → L ≤ ‖(t:A)‖) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ t : Λ, P t → ‖(t:A)‖ ≤ L+γ →
      ‖(t:A)‖ = L ∧ ∀ z : A, ‖z‖+‖(t:A)-z‖ ≤ L+γ →
        z ∈ thickening ρ (segment ℝ (0:A) (t:A)) := by
  let Good := fun (t : Λ) (γ : ℝ) => P t → ‖(t:A)‖ ≤ L+γ →
    ‖(t:A)‖ = L ∧ ∀ z : A, ‖z‖+‖(t:A)-z‖ ≤ L+γ →
      z ∈ thickening ρ (segment ℝ (0:A) (t:A))
  have mono {t : Λ} {a b : ℝ} (hab : a ≤ b) (h : Good t b) : Good t a := by
    intro ht hl
    obtain ⟨he,hz⟩ := h ht (by linarith)
    exact ⟨he,fun z k => hz z (by linarith)⟩
  have single (t : Λ) : ∃ b > 0, Good t b := by
    by_cases hp : P t
    · rcases (hL t hp).eq_or_lt with he|hl
      · obtain ⟨b,hb,hz⟩ := detour_gap (t:A) hρ
        exact ⟨b,hb,fun _ _ => ⟨he.symm,fun z h => hz z (by linarith)⟩⟩
      · exact ⟨(‖(t:A)‖-L)/2,by linarith,fun _ h => by exfalso; linarith⟩
    exact ⟨1,zero_lt_one,fun h => False.elim (hp h)⟩
  have many (F : Finset Λ) : ∃ b > 0, ∀ t ∈ F, Good t b := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert t F _ ih =>
      obtain ⟨a,ha,han⟩ := ih
      obtain ⟨b,hb,hbn⟩ := single t
      refine ⟨min a b,by positivity,fun u hu => ?_⟩
      rcases mem_insert.mp hu with rfl|hu
      · exact mono (min_le_right _ _) hbn
      · exact mono (min_le_left _ _) (han u hu)
  have hf := finite_periods hm hs (L+1)
  obtain ⟨b,hb,hg⟩ := many hf.toFinset
  refine ⟨min b 1,by positivity,fun t ht hl => ?_⟩
  have hh : t ∈ hf.toFinset := hf.mem_toFinset.mpr (show ‖(t:A)‖ ≤ L+1 by
    linarith [min_le_right b (1:ℝ)])
  exact mono (min_le_left _ _) (hg t hh) ht hl

/-- If the ranges of a function on a finite family of sets cover an
interval, the oscillations on those sets pay for its length. -/
theorem interval_charge {V B : Type*} {F : Finset V} (D : V → ℝ) (P : V → Set B)
    (f : B → ℝ) (hp : ∀ v, 0 ≤ D v)
    (hd : ∀ v, ∀ x ∈ P v, ∀ y ∈ P v, f y - f x ≤ D v)
    {a b : ℝ} (h : ∀ r ∈ Set.Icc a b, ∃ v ∈ F, ∃ z ∈ P v, f z = r) :
    b-a ≤ ∑ v ∈ F, D v := by
  induction F using Finset.strongInductionOn generalizing a with
  | _ F ih =>
    by_contra! hn
    have hab : a ≤ b := by linarith [sum_nonneg (s:=F) (fun i _ => hp i)]
    obtain ⟨v,hv,x,hx,he⟩ := h a ⟨le_rfl,hab⟩
    rw [← add_sum_erase _ _ hv] at hn
    obtain ⟨c,hc,hc'⟩ := exists_between (show a+D v < b-∑ i ∈ F.erase v, D i by linarith)
    have he' : ∀ r ∈ Set.Icc c b, ∃ i ∈ F.erase v, ∃ z ∈ P i, f z = r := by
      intro r hr
      have hu := hr.1
      obtain ⟨i,hi,y,hy,hy'⟩ := h r ⟨by linarith [hp v],hr.2⟩
      refine ⟨i,mem_erase.mpr ⟨?_,hi⟩,y,hy,hy'⟩
      rintro rfl
      linarith [hd _ _ hx _ hy]
    linarith [ih _ (erase_ssubset hv) he']

variable {T V E H : Type*} [MetricSpace T] [AddCommGroup H] {Λ : AddSubgroup A}

/-- Quotient map to a periodic metric space. -/
structure Projection (Λ : AddSubgroup A) (T : Type*) [MetricSpace T] where
  π : A → T
  periodic : ∀ x (l : Λ), π (x+l) = π x
  short : ∀ x y, dist (π x) (π y) ≤ ‖x-y‖

/-- The only input on components needed for a protrusion. -/
def HasArm (S : Set T) (ρ : ℝ) :=
  ∀ p ∈ S, ∃ U ⊆ S, IsPreconnected U ∧ p ∈ U ∧ ∃ q ∈ U, ρ ≤ dist p q

/-- Every minimizing translate misses some point of the support by 3ρ. -/
def Protrudes (Q : Projection Λ T) (S : Set T) (ρ L : ℝ) (P : Λ → Prop) :=
  ∀ t : Λ, P t → ‖(t:A)‖ = L → ∀ x : A,
    ∃ p ∈ S, ∀ z ∈ segment ℝ (0:A) (t:A), 3*ρ ≤ dist p (Q.π (x+z))

namespace Charts
variable {G : Network V E H} (C : Charts G Λ) (Q : Projection Λ T)

def Covers (S : Set T) (F : Finset V) :=
  ∀ y ∈ S, ∃ v ∈ F, ∃ z ∈ C.piece v, Q.π z = y

omit [ProperSpace A] [NormedSpace ℝ A] [StrictConvexSpace ℝ A] in
theorem protrusion_charge {S : Set T} {F U : Finset V} {ρ : ℝ} (hc : C.Covers Q S F)
    (ha : HasArm S ρ) {p : T} (hp : p ∈ S)
    (hf : ∀ v ∈ U, ∀ x ∈ C.piece v, ρ < dist p (Q.π x)) :
    ρ ≤ ∑ v ∈ F \ U, C.D v := by
  obtain ⟨B,hB,hc',h₀,q,hq,hl⟩ := ha p hp
  have hd (v : V) (x : A) (hx : x ∈ C.piece v) (y : A) (hy : y ∈ C.piece v) :
      dist p (Q.π y) - dist p (Q.π x) ≤ C.D v := by
    have hh := dist_triangle p (Q.π x) (Q.π y)
    linarith [Q.short x y,C.diam v y hy x hx]
  rw [← sub_zero ρ]
  apply interval_charge C.D C.piece (fun x => dist p (Q.π x)) C.nonneg hd
  intro r hr
  obtain ⟨y,hy,he⟩ := hc'.intermediate_value h₀ hq
    (show ContinuousOn (fun y => dist p y) B from (continuous_const.dist continuous_id).continuousOn)
    (show r ∈ Set.Icc (dist p p) (dist p q) from ⟨by simpa using hr.1,hr.2.trans hl⟩)
  obtain ⟨v,hv,z,hz,hzy⟩ := hc y (hB hy)
  have hzr : dist p (Q.π z) = r := hzy ▸ he
  refine ⟨v,mem_sdiff.mpr ⟨hv,?_⟩,z,hz,hzr⟩
  exact fun h => (not_lt_of_ge (hzr.trans_le hr.2)) (hf v h z hz)

omit [ProperSpace A] [StrictConvexSpace ℝ A] in
theorem active_far {t : Λ} {x : A} {s : Finset E} {ρ : ℝ}
    (hp : C.Polygon s t x) (hd : ∀ v, C.D v ≤ ρ)
    (ht : ∀ z : A, ‖z‖+‖(t:A)-z‖ ≤ G.cost C.D s →
      z ∈ thickening ρ (segment ℝ (0:A) (t:A)))
    {p : T} (hf : ∀ z ∈ segment ℝ (0:A) (t:A), 3*ρ ≤ dist p (Q.π (x+z))) :
    ∀ v ∈ G.active s, ∀ y ∈ C.piece v, ρ < dist p (Q.π y) := by
  intro v hv y hy
  obtain ⟨z,hz,l,hl⟩ := hp.2.2 v hv
  obtain ⟨w,hw,hn⟩ := mem_thickening_iff.mp (ht _ hl)
  have h₁ : dist (Q.π z) (Q.π (x+w)) < ρ := by
    rw [← Q.periodic z l]
    refine (Q.short _ _).trans_lt ?_
    rw [dist_eq_norm] at hn
    rw [show z+(l:A)-(x+w) = z+(l:A)-x-w by abel]
    exact hn
  have h₂ := (Q.short y z).trans ((C.diam v z hz y hy).trans (hd v))
  linarith [hf w hw,dist_triangle4 p (Q.π y) (Q.π z) (Q.π (x+w))]

/-- The strict slack depends only on the period data and the requested
tube radius. In particular it is independent of the number of ports,
the connected pieces, and the eventual choice of a fine grid. -/
theorem strict_gain {m L ρ : ℝ} (hm : 0 < m) (hL : L < 2*m)
    (hs : ∀ t : Λ, t ≠ 0 → m ≤ ‖(t:A)‖) (hρ : 0 < ρ)
    (P : Λ → Prop) (hmin : ∀ t, P t → L ≤ ‖(t:A)‖) :
    ∃ η > 0, ∀ (V E H : Type*) [AddCommGroup H] [Fintype H]
      (G : Network V E H) (C : Charts G Λ) (Q : Projection Λ T)
      (d : ℕ) (_ : Fintype.card H ≤ 2^d) (a : ℝ) (_ : 0 ≤ a) (_ : a ≤ ρ) (_ : d*a ≤ η)
      (_ : ∀ v, C.D v ≤ a) (S : Set T) (F : Finset V)
      (_ : C.Covers Q S F) (_ : HasArm S ρ) (_ : Protrudes Q S ρ L P)
      (s : Finset E) (_ : G.active s ⊆ F) (_ : G.boundary s = 0) (_ : G.residue s ≠ 0)
      (_ : ∀ t : Λ, C.χ t = G.residue s → P t),
      L+η ≤ ∑ v ∈ F, C.D v := by
  obtain ⟨γ,hγ,hnear⟩ := uniform_gap hm hs hρ P hmin
  let η := min (min γ (2*m-L)) ρ / 3
  have h₁ : 2*η < γ := by
    dsimp [η]
    linarith [(min_le_left (min γ (2*m-L)) ρ).trans (min_le_left _ _)]
  have h₂ : L+2*η < 2*m := by
    dsimp [η]
    linarith [(min_le_left (min γ (2*m-L)) ρ).trans (min_le_right _ _)]
  have h₃ : 2*η < ρ := by
    dsimp [η]
    linarith [min_le_right (min γ (2*m-L)) ρ]
  have hη : 0 < η := by
    have : 0 < 2*m-L := by linarith
    unfold η
    positivity
  refine ⟨η,hη,?_⟩
  intro V E H _ _ G C Q d hd a ha har hda hD S F hc harm hfar s hF hb hn hP
  obtain ⟨r,hr,hrd,hrb,hres,hcost,_⟩ := C.recover hd hb ha hD
  have hsub := (G.active_mono hr).trans hF
  have htot := sum_le_sum_of_subset_of_nonneg hsub (f:=C.D) (fun v _ _ => C.nonneg v)
  by_contra! hlt
  have hsmall : G.cost C.D r < L+2*η := by linarith
  have hne : r.Nonempty := by
    by_contra! he
    rw [he] at hres
    exact hn (by rw [← hres]; simp [Network.residue])
  obtain ⟨t,x,hpoly⟩ := C.one_polygon hrd hrb hne hs (hsmall.trans h₂)
  have hpt := hP t (hpoly.1.trans hres)
  obtain ⟨he,hz⟩ := hnear t hpt ((hpoly.2.1.trans hsmall.le).trans (by linarith))
  obtain ⟨p,hp,hpf⟩ := hfar t hpt he x
  have hsep := C.active_far Q hpoly (fun v => (hD v).trans har)
    (fun z h => hz z (h.trans (by linarith))) hpf
  have hrest := C.protrusion_charge Q hc harm hp hsep
  have heq := sum_sdiff (f:=C.D) hsub
  linarith [hpoly.2.1]

end Charts
end IsingCost

#print axioms IsingCost.finite_periods
#print axioms IsingCost.detour_gap
#print axioms IsingCost.uniform_gap
#print axioms IsingCost.interval_charge
#print axioms IsingCost.Charts.protrusion_charge
#print axioms IsingCost.Charts.active_far
#print axioms IsingCost.Charts.strict_gain
