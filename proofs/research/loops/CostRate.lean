import CostCross
import Tower
import Buffer

/-!
# From separated finite crossings to exponential upper bounds

All probabilities below are the two-replica finite Ising sums of Cover.
The local two-point bound and a one-step upper comparison for separated
patches are isolated as inputs. There is no independence assumption.
-/

open Finset IsingCover IsingTower Filter
open scoped Classical
noncomputable section
namespace IsingCost

variable {V E I : Type*}

structure Test (V E : Type*) where
  patch : Mask E
  f : V → ℝ
  h : ℝ
  u : ℝ
  i : ℕ
  width : 4*u < h

namespace Test

def price (T : Test V E) := T.h - 4*T.u

def event (T : Test V E) (G : Graph V E) (ω : Mask E) :=
  Bands.bandEvent G T.f T.h T.u T.i (ω ⊓ T.patch)

def pair (T : Test V E) (G : Graph V E) (x y : V) :=
  let l := Bands.lo T.h T.u T.i
  let r := Bands.hi T.h T.u T.i
  l-T.u ≤ T.f x ∧ T.f x ≤ l ∧ r ≤ T.f y ∧ T.f y ≤ r+T.u ∧
    G.Linked T.patch x y

theorem price_le {T : Test V E} {G : Graph V E} {x y : V} (h : T.pair G x y) :
    T.price ≤ T.f y - T.f x := by
  obtain ⟨_,h₁,h₂,_⟩ := h
  unfold price
  linarith [Bands.width T.h T.u T.i]

theorem pair_ne {T : Test V E} {G : Graph V E} {x y : V} (h : T.pair G x y) : x ≠ y := by
  rintro rfl
  have h' := price_le h
  unfold price at h'
  linarith [T.width]

theorem witness {T : Test V E} {G : Graph V E} {ω : Mask E} (h : T.event G ω) :
    ∃ x y, T.pair G x y ∧ G.Linked ω x y := by
  obtain ⟨x,y,h₁,h₂,h₃,h₄,p⟩ := h
  have q := G.linked_mono x y inf_le_left p
  exact ⟨x,y,⟨h₁,h₂,h₃,h₄,G.linked_mono _ _ inf_le_right q⟩,
    G.linked_mono _ _ inf_le_left q⟩

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The local covariance estimate is required only for the candidate
endpoints of the deterministic band. -/
theorem one {T : Test V E} {G : Graph V E} (hK : ∀ e, 0 ≤ G.K e)
    (n : ℕ) {B : ℝ} (hb : 0 ≤ B)
    (hc : ∀ x y, T.pair G x y → G.covariance x y / 2 ≤ B * scale (T.f y-T.f x) n) :
    G.prob (T.event G) ≤ (Fintype.card V:ℝ)^2 * B * scale T.price n := by
  let A := fun t : V × V => fun ω => T.pair G t.1 t.2 ∧ G.Linked ω t.1 t.2
  have h : ∀ t, G.prob (A t) ≤ B * scale T.price n := by
    rintro ⟨x,y⟩
    by_cases he : T.pair G x y
    · have h' : G.prob (A (x,y)) ≤ G.prob (fun ω => G.Linked ω x y) :=
        G.prob_mono hK fun _ h => h.2
      rw [G.connection_probability (pair_ne he)] at h'
      exact (h'.trans (hc x y he)).trans
        (mul_le_mul_of_nonneg_left (scale_anti (price_le he) n) hb)
    · have h' : G.prob (A (x,y)) = 0 := by simp [Graph.prob,A,he]
      rw [h']
      exact mul_nonneg hb (scale_pos _ _).le
  have hm : G.prob (T.event G) ≤ G.prob (fun ω => ∃ i ∈ univ, A i ω) := by
    apply G.prob_mono hK
    intro ω hω
    obtain ⟨x,y,he⟩ := witness hω
    exact ⟨(x,y),mem_univ _,he⟩
  refine ((hm.trans (G.union_bound hK univ A)).trans
    (sum_le_card_nsmul univ _ _ (fun t _ => h t))).trans_eq ?_
  rw [card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul]
  ring

end Test

/-- A sufficient one-step comparison supplied by the shell theorem for
a response on one patch and a joint response on earlier patches. -/
theorem shell_step {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y] [Nonempty S]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y]
    (M : IsingBuffer.Model S X Y) {δ : ℝ} (hz : 0 ≤ δ) (hδ : δ ≤ 1/12)
    (hm : ∀ x y, M.Mixing (IsingBuffer.pin x) (IsingBuffer.pin y) δ)
    {K : X → X → ℝ} {J : Y → Y → ℝ} (hk : ∀ x y, 0 ≤ K x y) (hj : ∀ x y, 0 ≤ J x y) :
    IsingBuffer.replica M.joint (IsingBuffer.pairResponse K J) ≤
      2 * IsingBuffer.replica M.inner K * IsingBuffer.replica M.outer J := by
  have h := (abs_le.mp (M.separated hz (by linarith) hm hk hj)).2
  have h₀ := mul_nonneg (IsingBuffer.replica_nonneg M.inner_law hk)
    (IsingBuffer.replica_nonneg M.outer_law hj)
  linarith [mul_le_mul_of_nonneg_right (show 12*δ ≤ 1 by linarith) h₀]

section Finite

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def meet (G : Graph V E) (A : I → Mask E → Prop) (J : Finset I) :=
  G.prob (fun ω => ∀ i ∈ J, A i ω)

/-- The only joint estimate needed on these patches. -/
def Separated (G : Graph V E) (A : I → Mask E → Prop) (F : Finset I) :=
  ∀ i ∈ F, ∀ J ⊆ F, i ∉ J →
    meet G A (insert i J) ≤ 2*G.prob (A i)*meet G A J

theorem separated_product {G : Graph V E} (hK : ∀ e, 0 ≤ G.K e)
    {A : I → Mask E → Prop} {F J : Finset I} (hs : Separated G A F) (hj : J ⊆ F) :
    meet G A J ≤ ∏ i ∈ J, 2 * G.prob (A i) := by
  induction J using Finset.induction_on with
  | empty => simp [meet,G.prob_univ]
  | @insert i J hi ih =>
    obtain ⟨hx,hj⟩ := insert_subset_iff.mp hj
    rw [prod_insert hi]
    exact (hs i hx J hj hi).trans (mul_le_mul_of_nonneg_left (ih hj)
      (mul_nonneg (by norm_num) (G.prob_nonneg hK _)))

theorem joint_cost {G : Graph V E} (hK : ∀ e, 0 ≤ G.K e)
    {A : I → Mask E → Prop} {F J : Finset I} (hs : Separated G A F) (hj : J ⊆ F)
    (n : ℕ) {D : ℝ} {c : I → ℝ}
    (hp : ∀ i ∈ F, G.prob (A i) ≤ D * scale (c i) n) :
    meet G A J ≤ (2*D)^J.card * scale (∑ i ∈ J, c i) n := by
  refine (separated_product hK hs hj).trans ?_
  have h := Finset.prod_le_prod₀ (s:=J) (f:=fun i => 2 * G.prob (A i))
    (g:=fun i => (2*D) * scale (c i) n)
    (fun i _ => mul_nonneg (by norm_num) (G.prob_nonneg hK _))
    (fun i hi => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hp i (hj hi)) (by norm_num))
  unfold scale at *
  simpa only [prod_mul_distrib,prod_const,mul_pow,← Real.exp_sum,← sum_mul,sum_neg_distrib] using h

/-- A union over the fixed catalogue of occupied band subsets. -/
theorem catalogue {G : Graph V E} (hK : ∀ e, 0 ≤ G.K e)
    {A : I → Mask E → Prop} {F : Finset I} (hs : Separated G A F)
    (n : ℕ) {D L : ℝ} (hd : 1 ≤ 2*D) {c : I → ℝ}
    (hp : ∀ i ∈ F, G.prob (A i) ≤ D * scale (c i) n)
    {U : Mask E → Prop}
    (hc : ∀ ω, U ω → ∃ J ⊆ F, L ≤ ∑ i ∈ J, c i ∧ ∀ i ∈ J, A i ω) :
    G.prob U ≤ (2:ℝ)^F.card * (2*D)^F.card * scale L n := by
  let R := fun J : Finset I => fun ω => (L ≤ ∑ i ∈ J, c i) ∧ ∀ i ∈ J, A i ω
  have h₁ : G.prob U ≤ G.prob (fun ω => ∃ J ∈ F.powerset, R J ω) := by
    apply G.prob_mono hK
    intro ω hu
    obtain ⟨J,hj,hk⟩ := hc ω hu
    exact ⟨J,mem_powerset.mpr hj,hk⟩
  have h₂ (J : Finset I) (hj : J ∈ F.powerset) :
      G.prob (R J) ≤ (2*D)^F.card * scale L n := by
    have hh := mem_powerset.mp hj
    by_cases h : L ≤ ∑ i ∈ J, c i
    · have hk : G.prob (R J) ≤ meet G A J := G.prob_mono hK fun _ h => h.2
      refine (hk.trans (joint_cost hK hs hh n hp)).trans ?_
      exact mul_le_mul (pow_le_pow_right₀ hd (card_le_card hh)) (scale_anti h n)
        (scale_pos _ _).le (pow_nonneg (by linarith) _)
    · have hk : G.prob (R J) = 0 := by simp [R,Graph.prob,h]
      exact hk.trans_le (mul_nonneg (pow_nonneg (by linarith) _) (scale_pos _ _).le)
  refine ((h₁.trans (G.union_bound hK _ R)).trans (sum_le_card_nsmul _ _ _ h₂)).trans_eq ?_
  rw [card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]

end Finite

/-- One connected piece and the selected annuli. All coordinates here
belong to the limiting set, with no dependence on n. -/
structure Plan (T : Type*) [MetricSpace T] where
  P : Set T
  p : T
  q : T
  ports : Finset ℝ
  M : ℕ
  h : ℝ
  u : ℝ
  ε : ℝ
  connected : IsPreconnected P
  left : p ∈ P
  right : q ∈ P
  hpos : 0 < h
  upos : 0 < u
  width : 4*u < h
  total : M*h = dist p q
  loss : 4*ports.card*h + 4*M*u < ε

namespace Plan
variable {T : Type*} [MetricSpace T]

/-- Singleton pieces can simply be omitted from the probability test. -/
theorem exists_plan {P : Set T} (hc : IsPreconnected P) {p q : T}
    (hp : p ∈ P) (hq : q ∈ P) (hne : p ≠ q) (F : Finset ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ W : Plan T, W.P = P ∧ W.p = p ∧ W.q = q ∧ W.ports = F ∧ W.ε = ε := by
  obtain ⟨M,h,u,hh,hu,hl,hd,hε⟩ := Bands.parameters (dist_pos.mpr hne) he F.card
  exact ⟨⟨P,p,q,F,M,h,u,ε,hc,hp,hq,hh,hu,hl,hd,hε⟩,rfl,rfl,rfl,rfl,rfl⟩

variable [Fintype I] (W : I → Plan T)

abbrev Label (I : Type*) := Σ _ : I, ℕ

def labels : Finset (Label I) :=
  univ.sigma fun i => (range (W i).M).filter (Bands.Safe (W i).h (W i).ports)

def test (f : I → V → ℝ) (P : I → Mask E) (k : Label I) : Test V E :=
  ⟨P k.1,f k.1,(W k.1).h,(W k.1).u,k.2,(W k.1).width⟩

def totalCost := ∑ i, (dist (W i).p (W i).q - (W i).ε)

omit [Fintype I] in
def Good (G : Graph V E) (f : I → V → ℝ) (P : I → Mask E) (ω : Mask E) :=
  ∀ i, Bands.SmallSteps G (P i) (f i) (W i).u ∧
    Bands.Exits G (W i).P (W i).p (W i).ports (f i) (W i).u (ω ⊓ P i)

theorem certificate (G : Graph V E) (f : I → V → ℝ) (P : I → Mask E) {ω : Mask E}
    (h : Good W G f P ω) :
    ∃ J ⊆ labels W, totalCost W ≤ ∑ k ∈ J, (test W f P k).price ∧
      ∀ k ∈ J, (test W f P k).event G ω := by
  have hs (i : I) : Bands.SmallSteps G (ω ⊓ P i) (f i) (W i).u := by
    intro e he
    exact (h i).1 e (Bool.le_iff_imp.mp ((inf_le_right : ω ⊓ P i ≤ P i) e) he)
  choose F hsub hcost hhit using fun i =>
    Bands.force_bands G (W i).connected (W i).left (W i).right (W i).hpos
      (W i).upos (W i).width (W i).total (W i).loss (hs i) (h i).2
  refine ⟨univ.sigma F,?_,?_,?_⟩
  · intro k hk
    exact mem_sigma.mpr ⟨mem_univ _,hsub k.1 (mem_sigma.mp hk).2⟩
  · rw [sum_sigma,totalCost]
    apply sum_le_sum
    intro i _
    simpa only [test,Test.price,sum_const,nsmul_eq_mul] using (hcost i).le
  · intro k hk
    exact hhit k.1 k.2 (mem_sigma.mp hk).2

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem estimate (G : Graph V E) (f : I → V → ℝ) (P : I → Mask E)
    (hK : ∀ e, 0 ≤ G.K e) (n : ℕ) {B D : ℝ} (hb : 0 ≤ B)
    (hd : 1 ≤ 2*D) (hv : (Fintype.card V:ℝ)^2 * B ≤ D)
    (hc : ∀ k ∈ labels W, ∀ x y, (test W f P k).pair G x y →
      G.covariance x y / 2 ≤ B * scale (f k.1 y-f k.1 x) n)
    (hs : Separated G (fun k => (test W f P k).event G) (labels W))
    {U : Mask E → Prop} (he : ∀ ω, U ω → Good W G f P ω) :
    G.prob U ≤ (2:ℝ)^(labels W).card * (2*D)^(labels W).card * scale (totalCost W) n := by
  refine catalogue hK hs n hd (c:=fun k => (test W f P k).price) ?_
    (fun ω hu => certificate W G f P (he ω hu))
  intro k hk
  exact (Test.one (T:=test W f P k) hK n hb (hc k hk)).trans
    (mul_le_mul_of_nonneg_right hv (scale_pos _ _).le)

end Plan

/-- Input for a sequence of finite graphs. A layout supplies only local
tests, the single-band covariance estimates, the one-step upper bound and
geometric exits. The polynomial prefactor includes the endpoint count. -/
structure Layout {T : Type*} [MetricSpace T] [Fintype I] (W : I → Plan T)
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph V E) (U : Mask E → Prop) (n : ℕ) (D : ℝ) where
  f : I → V → ℝ
  P : I → Mask E
  B : ℝ
  nonneg : ∀ e, 0 ≤ G.K e
  pos : 0 ≤ B
  ample : 1 ≤ 2*D
  volume : (Fintype.card V:ℝ)^2 * B ≤ D
  covariance : ∀ k ∈ Plan.labels W, ∀ x y, (Plan.test W f P k).pair G x y →
    G.covariance x y / 2 ≤ B * scale (f k.1 y-f k.1 x) n
  separated : Separated G (fun k => (Plan.test W f P k).event G) (Plan.labels W)
  exits : ∀ ω, U ω → Plan.Good W G f P ω

theorem upper_rate {T : Type*} [MetricSpace T] [Fintype I] (W : I → Plan T)
    {V E : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Fintype (E n)]
    [∀ n, DecidableEq (V n)] [∀ n, DecidableEq (E n)]
    (G : ∀ n, Graph (V n) (E n)) (U : ∀ n, Mask (E n) → Prop)
    {C : ℝ} {k : ℕ} (h : ∀ᶠ n in atTop, Nonempty (Layout W (G n) (U n) n (C*(n:ℝ)^k)))
    {a : ℝ} (ha : a < Plan.totalCost W) :
    ∀ᶠ n in atTop, (G n).prob (U n) ≤ scale a n := by
  let j := (Plan.labels W).card
  filter_upwards [h,absorb (C:=(2:ℝ)^j*(2*C)^j) ha (k*j)] with n hn he
  obtain ⟨M⟩ := hn
  refine (Plan.estimate W (G n) M.f M.P M.nonneg n M.pos M.ample M.volume
    M.covariance M.separated M.exits).trans ?_
  rw [← mul_assoc (2:ℝ) C,mul_pow,← pow_mul,← mul_assoc]
  exact he

end IsingCost

#print axioms IsingCost.Test.witness
#print axioms IsingCost.Test.one
#print axioms IsingCost.shell_step
#print axioms IsingCost.separated_product
#print axioms IsingCost.joint_cost
#print axioms IsingCost.catalogue
#print axioms IsingCost.Plan.exists_plan
#print axioms IsingCost.Plan.certificate
#print axioms IsingCost.Plan.estimate
#print axioms IsingCost.upper_rate
