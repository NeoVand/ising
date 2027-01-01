import CostJoin
import Mathlib.Topology.MetricSpace.Closeds

/-!
# Large packings and compactness of the winding support

We handle the alternative to the finite slicing argument, then use
compactness of the Hausdorff space of supports to make rates uniform.
-/

open IsingCover Finset Filter IsingTower Metric TopologicalSpace
open scoped Classical Topology
noncomputable section
namespace IsingCost

variable {T : Type*} [MetricSpace T]

def Packing (S : Set T) (b : ℝ) (F : Finset T) :=
  (∀ x ∈ F, x ∈ S) ∧ ∀ x ∈ F, ∀ y ∈ F, x ≠ y → b < dist x y

theorem large_packing {S : Set T} (hn : ¬Nonempty (Nets S)) {r : ℝ} (hr : 0 < r) (K : ℝ) :
    ∃ b > 0, b ≤ r ∧ ∃ F : Finset T, Packing S b F ∧ K < (F.card:ℝ) * b := by
  by_contra! h
  have hc (b : ℝ) (hb : 0 < b) (hu : b ≤ r) :
      ∃ F : Finset T, (F.card:ℝ) * b ≤ K ∧ ∀ x ∈ S, ∃ y ∈ F, dist x y ≤ b := by
    let I := {k : ℕ | ∃ F : Finset T, Packing S b F ∧ F.card = k}
    have he : I.Nonempty := ⟨0,∅,by simp [Packing],rfl⟩
    have hi : BddAbove I := by
      obtain ⟨m,hm⟩ := exists_nat_gt (K/b)
      refine ⟨m,?_⟩
      rintro _ ⟨F,hF,rfl⟩
      have h' := ((le_div_iff₀ hb).mpr (h b hb hu F hF)).trans hm.le
      exact_mod_cast h'
    obtain ⟨F,hF,hc⟩ := Nat.sSup_mem he hi
    refine ⟨F,h b hb hu F hF,?_⟩
    intro x hx
    by_contra! hh
    have hxF : x ∉ F := by
      intro hx'
      have h' := hh x hx'
      simp [hb.not_gt] at h'
    have hm : Packing S b (insert x F) := by
      refine ⟨fun y hy => ?_,?_⟩
      · rcases mem_insert.mp hy with rfl|hy
        · exact hx
        exact hF.1 _ hy
      intro y hy z hz hyz
      rcases mem_insert.mp hy with rfl|hy₁ <;> rcases mem_insert.mp hz with rfl|hz₁
      · exact False.elim (hyz rfl)
      · exact hh _ hz₁
      · rw [dist_comm]; exact hh _ hy₁
      exact hF.2 _ hy₁ _ hz₁ hyz
    have ht := le_csSup hi (show (insert x F).card ∈ I from ⟨_,hm,rfl⟩)
    rw [card_insert_of_notMem hxF,hc] at ht
    omega
  let ρ := fun n : ℕ => r * (1 / (n+1:ℝ))
  have hp (n : ℕ) : 0 < ρ n := by unfold ρ; positivity
  have hu (n : ℕ) : ρ n ≤ r :=
    mul_le_of_le_one_right hr.le ((div_le_one (by positivity)).mpr (by simp))
  choose F hf hg using fun n => hc _ (hp n) (hu n)
  apply hn
  refine ⟨⟨ρ,F,K,hp,?_,hf,hg⟩⟩
  simpa [ρ] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul r

section Pack

variable {V E : Type*}

/-- A test on the annulus between b/32 and 7b/32. -/
def radialTest (E : Type*) (z : V → T) (p : T) {b : ℝ} (hb : 0 < b) : Test V E :=
  ⟨⊤,fun v => dist (z v) p,b/4,b/32,0,by linarith⟩

theorem radial_apart {p q : T} {b : ℝ} (h : b < dist p q) (hb : 0 < b)
    {x y : T} (hx : dist x p ≤ 7*b/32) (hy : dist y q ≤ 7*b/32) : b/2 < dist x y := by
  rw [dist_comm] at hx
  linarith [dist_triangle4 p x y q]

theorem radial_cross {G : Graph V E} {z : V → T} {S : Set T} {p : T} (hp : p ∈ S)
    {r b : ℝ} (hb : 0 < b) (hr : b ≤ r) (ht : Tiny G z (b/32))
    {ω : Mask E} (hw : Window G z S r (b/32) ω) :
    (radialTest E z p hb).event G ω := by
  obtain ⟨σ,hσ⟩ := hw
  obtain ⟨x,y,hx,hy,pth⟩ := hσ.arm p hp
  have he := G.linked_mono x y hσ.sub pth
  simp only [Test.event,radialTest,inf_top_eq,Bands.bandEvent,Bands.lo,Bands.hi,
    Nat.cast_zero,zero_mul,zero_add]
  exact Bands.trim G (by positivity) (by linarith)
    (fun e _ => (abs_dist_sub_le _ _ p).trans (ht e)) he (by linarith)
    (by rw [dist_comm (z y) p]; linarith [dist_triangle (z x) p (z y)])

end Pack

variable {V E : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Fintype (E n)]
  [∀ n, DecidableEq (V n)] [∀ n, DecidableEq (E n)]
  (G : ∀ n, Graph (V n) (E n)) (z : ∀ n, V n → T)

def PackingInput (S : Set T) (a₀ : ℝ) :=
  ∀ b : ℝ, ∀ hb : 0 < b, b ≤ a₀ → ∀ F, Packing S b F →
  ∃ (C : ℝ) (k : ℕ), ∀ᶠ n in atTop,
    let W := fun p => radialTest (E n) (z n) p hb
    (∀ e, 0 ≤ (G n).K e) ∧ Tiny (G n) (z n) (b/32) ∧
    Separated (G n) (fun p => (W p).event (G n)) F ∧
    ∃ B : ℝ, 0 ≤ B ∧ (Fintype.card (V n):ℝ)^2 * B ≤ C*(n:ℝ)^k ∧
    ∀ p ∈ F, ∀ x y, (W p).pair (G n) x y →
       (G n).covariance x y / 2 ≤ B * scale ((W p).f y-(W p).f x) n

theorem packing_bound {S : Set T} {r a₀ : ℝ} (hr : 0 < r) (ha : 0 < a₀)
    (hi : PackingInput G z S a₀) (hn : ¬ Nonempty (Nets S)) (L : ℝ) :
    LocalRate G z S r L := by
  obtain ⟨b,hb,hu,F,hF,hc⟩ := large_packing hn (lt_min hr ha) (8*L)
  obtain ⟨C,k,hk⟩ := hi b hb (hu.trans (min_le_right _ _)) F hF
  have hL : L < ∑ _p ∈ F, b/8 := by rw [sum_const,nsmul_eq_mul]; linarith
  refine ⟨b/32,by positivity,?_⟩
  filter_upwards [hk,absorb (C:=(2*C)^F.card) hL (k*F.card)] with n hg hh
  obtain ⟨hK,ht,hs,B,hB,hv,hp⟩ := hg
  let W := fun p => radialTest (E n) (z n) p hb
  let A := fun p => (W p).event (G n)
  have hm : (G n).prob (Window (G n) (z n) S r (b/32)) ≤ meet (G n) A F :=
    (G n).prob_mono hK fun _ hw p hf =>
      radial_cross (hF.1 p hf) hb (hu.trans (min_le_left _ _)) ht hw
  have he (p : T) (hf : p ∈ F) : (G n).prob (A p) ≤ C*(n:ℝ)^k * scale (b/8) n := by
    have h₁ := Test.one (T:=W p) hK n hB (hp p hf)
    rw [show (W p).price = b/8 by simp only [W,radialTest,Test.price]; ring] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right hv (scale_pos _ _).le)
  refine (hm.trans (joint_cost hK hs (Subset.refl _) n (c:=fun _ => b/8) he)).trans ?_
  rw [← mul_assoc (2:ℝ) C,mul_pow,← pow_mul]
  exact hh


/-- A support records the endpoints of an occupied subgraph, including
a long arm from each recorded point. -/
def Observed {U F : Type*} (g : Graph U F) (w : U → T) (r : ℝ)
    (ω : Mask F) (S : NonemptyCompacts T) :=
  ∃ σ ≤ ω, (∀ e, σ e = true → w (g.src e) ∈ S ∧ w (g.dst e) ∈ S) ∧
    ∀ p ∈ S, ∃ x y, w x = p ∧ r ≤ dist (w x) (w y) ∧ g.Linked σ x y

theorem near_point {S R : NonemptyCompacts T} {δ : ℝ} (h : dist S R < δ)
    {p : T} (hp : p ∈ S) : ∃ q ∈ R, dist p q < δ :=
  exists_dist_lt_of_hausdorffDist_lt hp h (edist_ne_top S R)

theorem observed_window {U F : Type*} {g : Graph U F} {w : U → T} {r δ : ℝ}
    {ω : Mask F} {S R : NonemptyCompacts T} (h : Observed g w r ω R) (hd : dist R S < δ) :
    Window g w S r δ ω := by
  obtain ⟨σ,hs,he,ha⟩ := h
  refine ⟨σ,hs,fun e h => ⟨mem_thickening_iff.mpr (near_point hd (he e h).1),
    mem_thickening_iff.mpr (near_point hd (he e h).2)⟩,?_⟩
  intro p hp
  rw [dist_comm] at hd
  obtain ⟨q,hq,hdq⟩ := near_point hd hp
  obtain ⟨x,y,rfl,hx,hy⟩ := ha q hq
  exact ⟨x,y,by rwa [dist_comm],hx,hy⟩

def Approached (P : ∀ n, Mask (E n) → NonemptyCompacts T → Prop) (S : NonemptyCompacts T) :=
  ∀ δ > 0, ∃ᶠ n in atTop, ∃ ω R, P n ω R ∧ dist R S < δ

omit [∀ n, Fintype (V n)] [∀ n, Fintype (E n)] [∀ n, DecidableEq (V n)] [∀ n, DecidableEq (E n)] in
theorem approached_arm {r : ℝ} (hr : 0 < r)
    (ht : ∀ δ > 0, ∀ᶠ n in atTop, Tiny (G n) (z n) δ)
    {P : ∀ n, Mask (E n) → NonemptyCompacts T → Prop}
    (ho : ∀ n ω R, P n ω R → Observed (G n) (z n) r ω R)
    {S : NonemptyCompacts T} (hs : Approached P S) : HasArm (S : Set T) (r/2) := by
  intro p hp
  refine ⟨connectedComponentIn (S : Set T) p,connectedComponentIn_subset _ _,
    isPreconnected_connectedComponentIn,mem_connectedComponentIn hp,?_⟩
  by_contra! hn
  let := isCompact_iff_compactSpace.mp S.isCompact
  let I := {s : Set S // IsClopen s ∧ (⟨p,hp⟩ : S) ∈ s}
  let F := {v : S | r/2 ≤ dist p v.val}
  have hF : IsCompact F :=
    (isClosed_le continuous_const (continuous_const.dist continuous_subtype_val)).isCompact
  have hd : Disjoint F (⋂ i : I, i.val) := by
    rw [← connectedComponent_eq_iInter_isClopen]
    apply Set.disjoint_left.mpr
    intro q hq he
    have hm : q.val ∈ connectedComponentIn (S : Set T) p := by
      rw [connectedComponentIn_eq_image hp]
      exact ⟨q,he,rfl⟩
    exact (hn _ hm).not_ge hq
  obtain ⟨M,hM⟩ := hF.elim_finite_subfamily_closed (fun i : I => i.val)
    (fun i => i.2.1.isClosed) hd
  let W := ⋂ i ∈ M, i.val
  have hw : IsClopen W := isClopen_biInter_finset (fun i _ => i.2.1)
  have hpw : (⟨p,hp⟩ : S) ∈ W := Set.mem_iInter₂.mpr (fun i _ => i.2.2)
  let A := Subtype.val '' W
  let B := Subtype.val '' Wᶜ
  have ha : IsCompact A := hw.isClosed.isCompact.image continuous_subtype_val
  have hb : IsCompact B := hw.compl.isClosed.isCompact.image continuous_subtype_val
  obtain ⟨b,hb₀,hb'⟩ := collar ha hb.isClosed hr
  let δ := min b (r/8)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ₁ : δ ≤ b := min_le_left _ _
  have hδ₂ : δ ≤ r/8 := min_le_right _ _
  obtain ⟨n,⟨ω,R,hR,hdR⟩,ht⟩ :=
    frequently_iff_forall_eventually_exists_and.mp (hs δ hδ) (ht δ hδ)
  obtain ⟨σ,hσ⟩ := observed_window (ho n ω R hR) hdR
  obtain ⟨x,y,hx,hy,hwk⟩ := hσ.arm p hp
  let C := fun i => decide (z n i ∈ thickening δ A)
  have hx' : C x = true := decide_eq_true (mem_thickening_iff.mpr ⟨p,⟨_,hpw,rfl⟩,hx⟩)
  have hy' : C y ≠ true := by
    intro he
    obtain ⟨_,⟨q,hq,rfl⟩,hzy⟩ := mem_thickening_iff.mp (of_decide_eq_true he)
    have hdq : dist p q.val < r/2 :=
      lt_of_not_ge (fun hh => (Set.disjoint_left.mp hM (show q ∈ F from hh)) hq)
    rw [dist_comm (z n y)] at hzy
    linarith [dist_triangle4 (z n x) p q.val (z n y)]
  obtain ⟨i,j,hi,hj,_,e,he,hij⟩ := first_exit hwk hx' hy'
  have hj' : z n j ∈ thickening δ (S : Set T) ∧ dist (z n i) (z n j) ≤ δ := by
    rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨(hσ.near e he).2,ht e⟩
    · rw [dist_comm]
      exact ⟨(hσ.near e he).1,ht e⟩
  obtain ⟨q,hq,hdq⟩ := mem_thickening_iff.mp hj'.1
  have hwq : (⟨q,hq⟩ : S) ∈ Wᶜ :=
    fun h => hj (decide_eq_true (mem_thickening_iff.mpr ⟨q,⟨_,h,rfl⟩,hdq⟩))
  have hjb : z n j ∈ thickening δ B := mem_thickening_iff.mpr ⟨q,⟨_,hwq,rfl⟩,hdq⟩
  obtain ⟨_,⟨⟨u,hu,rfl⟩,v,hv,heq⟩,_⟩ := hb' (z n i)
    (thickening_mono hδ₁ A (of_decide_eq_true hi)) (z n j)
    (thickening_mono hδ₁ B hjb) (hj'.2.trans hδ₁)
  exact hv ((Subtype.ext heq : v = u).symm ▸ hu)


/-- A finite subcover gives a common exponent even if the local gain
depends on the limiting support. -/
theorem compact_rate [CompactSpace T] {r L : ℝ} (hr : 0 < r)
    (hk : ∀ᶠ n in atTop, ∀ e, 0 ≤ (G n).K e)
    {P : ∀ n, Mask (E n) → NonemptyCompacts T → Prop}
    (ho : ∀ n ω R, P n ω R → Observed (G n) (z n) r ω R)
    (hl : ∀ S, Approached P S → ∃ b > L, LocalRate G z (S : Set T) (r/2) b) :
    ∃ a > L, ∀ᶠ n in atTop,
      (G n).prob (fun ω => ∃ S, P n ω S) ≤ scale a n := by
  let hit := fun n (S : NonemptyCompacts T) δ ω => ∃ R, P n ω R ∧ dist R S < δ
  have hh (S : NonemptyCompacts T) : ∃ δ > 0, ∃ b > L,
      ∀ᶠ n in atTop, (G n).prob (hit n S δ) ≤ scale b n := by
    by_cases hs : Approached P S
    · obtain ⟨b,hb,δ,hd,hw⟩ := hl S hs
      refine ⟨δ,hd,b,hb,?_⟩
      filter_upwards [hw,hk] with n hn hK
      refine le_trans ((G n).prob_mono hK ?_) hn
      rintro ω ⟨R,hR,hdR⟩
      obtain ⟨σ,h₁,h₂,h₃⟩ := ho n ω R hR
      exact observed_window (r:=r/2) (R:=R) ⟨σ,h₁,h₂,fun p hp => by
        obtain ⟨x,y,hx,hy,hz⟩ := h₃ p hp
        exact ⟨x,y,hx,by linarith,hz⟩⟩ hdR
    unfold Approached at hs
    push Not at hs
    obtain ⟨δ,hd,hh⟩ := hs
    refine ⟨δ,hd,L+1,by linarith,?_⟩
    filter_upwards [hh] with n hn
    have hu : ∀ ω, ¬ hit n S δ ω := by
      rintro ω ⟨R,hR,hdR⟩
      exact (hn ω R hR).not_gt hdR
    rw [show (G n).prob (hit n S δ) = 0 by simp [Graph.prob,hu]]
    exact (scale_pos _ _).le
  choose δ hd b hb he using hh
  obtain ⟨F,hfull,hF⟩ := (isCompact_univ (X:=NonemptyCompacts T)).elim_nhds_subcover
    (fun S => ball S (δ S)) (fun _ _ => ball_mem_nhds _ (hd _))
  have hc : ∃ c > L, ∀ S ∈ F, c ≤ b S := by
    clear hF hfull
    induction F using Finset.induction_on with
    | empty => exact ⟨L+1,by linarith,by simp⟩
    | @insert i F _ ih =>
      obtain ⟨c,hc,hf⟩ := ih
      refine ⟨min c (b i),lt_min hc (hb i),?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact min_le_right _ _
      exact (min_le_left _ _).trans (hf _ hj)
  obtain ⟨c,hc,hf⟩ := hc
  obtain ⟨a,ha,ha'⟩ := exists_between hc
  refine ⟨a,ha,?_⟩
  filter_upwards [hk,F.eventually_all.mpr (fun i _ => he i),
    absorb (C:=(F.card:ℝ)) ha' 0] with n hK hn he'
  let A := fun S => hit n S (δ S)
  have hm : (G n).prob (fun ω => ∃ S, P n ω S) ≤ (G n).prob (fun ω => ∃ S ∈ F, A S ω) := by
    apply (G n).prob_mono hK
    rintro ω ⟨R,hR⟩
    obtain ⟨S,hs,hx⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ R))
    exact ⟨S,hs,R,hR,hx⟩
  refine ((hm.trans ((G n).union_bound hK F A)).trans
    (sum_le_card_nsmul _ _ (scale c n) (fun S hs => (hn S hs).trans
      (scale_anti (hf S hs) n)))).trans ?_
  simpa [nsmul_eq_mul] using he'

end IsingCost

#print axioms IsingCost.large_packing
#print axioms IsingCost.radial_apart
#print axioms IsingCost.radial_cross
#print axioms IsingCost.packing_bound
#print axioms IsingCost.near_point
#print axioms IsingCost.observed_window
#print axioms IsingCost.approached_arm
#print axioms IsingCost.compact_rate
