import CostTrack
import CostExit

/-!
# From limiting supports to the local winding exponent

The quotient carries the metric induced by the ambient norm. A support
arising as a limit of marked walks admits approximate lifted realizations
at every precision. We derive quantitative local rate certificates using
the finite parity reduction, the strict detour estimate, and the radial
partitions. The limiting-support hypothesis contains no probability bound.
-/

open IsingCover IsingCover.Periodic Metric Finset Filter IsingTower
open scoped Classical
noncomputable section
namespace IsingCost

variable {A B T H I : Type*} [NormedAddCommGroup A] [AddCommGroup B] [MetricSpace T]
  [AddCommGroup H] {Λ : AddSubgroup A}

/-- Metric quotient, systole, and a period map into a binary group. -/
structure Deck (Λ : AddSubgroup A) (T H : Type*) [MetricSpace T] [AddCommGroup H] where
  Q : Projection Λ T
  onto : Function.Surjective Q.π
  approx : ∀ x y b, dist (Q.π x) (Q.π y) < b → ∃ l : Λ, ‖x-(l:A)-y‖ < b
  m : ℝ
  pos : 0 < m
  systole : ∀ t : Λ, t ≠ 0 → m ≤ ‖(t:A)‖
  χ : Λ →+ H
  twice : ∀ t, χ t + χ t = 0

namespace Deck
variable (D : Deck Λ T H)

def origin (p : T) := Function.surjInv D.onto p

theorem proj_origin (p : T) : D.Q.π (D.origin p) = p := Function.surjInv_eq _ _

/-- Lift the patch into a ball of radius m/5 around a fixed representative. -/
def localPiece (W : Plan T) := {x | D.Q.π x ∈ W.P ∧ ‖x-D.origin W.p‖ < D.m/5}

theorem lift_point {W : Plan T} {y : T} (hy : y ∈ W.P)
    (hd : ∀ z ∈ W.P, dist W.p z < D.m/5) :
    ∃ x ∈ D.localPiece W, D.Q.π x = y := by
  obtain ⟨x,rfl⟩ := D.onto y
  obtain ⟨l,hl⟩ := D.approx x (D.origin W.p) (D.m/5)
    (by rw [D.proj_origin,dist_comm]; exact hd _ hy)
  have he : D.Q.π (x-(l:A)) = D.Q.π x := by
    simpa [sub_eq_add_neg] using D.Q.periodic x (-l)
  exact ⟨_,⟨he.symm ▸ hy,hl⟩,he⟩

theorem isometric {W : Plan T} {x y : A} (hx : x ∈ D.localPiece W)
    (hy : y ∈ D.localPiece W) :
    ‖x-y‖ = dist (D.Q.π x) (D.Q.π y) := by
  refine le_antisymm ?_ (D.Q.short _ _)
  by_contra! h
  obtain ⟨l,hl⟩ := D.approx x y _ h
  have hn : l ≠ 0 := by
    rintro rfl
    simp at hl
  have hnear : ‖x-y‖ < 2*D.m/5 := by
    have ht := dist_triangle_right x y (D.origin W.p)
    simp only [dist_eq_norm] at ht
    linarith [hx.2,hy.2]
  have hlt : ‖(l:A)‖ ≤ ‖x-y‖ + ‖x-(l:A)-y‖ := by
    nth_rw 1 [show (l:A) = (x-y)-(x-(l:A)-y) by abel]
    exact norm_sub_le _ _
  linarith [D.systole l hn,D.pos]

variable {S : Set T} {a r δ : ℝ} {W : I → Plan T} {R : I → Set T}

def tiles (h : Plan.Partition W S R a r δ) : Tiles I Λ H where
  χ := D.χ
  twice := D.twice
  piece i := D.localPiece (W i)
  D i := dist (W i).p (W i).q
  nonneg _ := dist_nonneg
  diam i _ hx _ hy := (D.isometric hy hx).trans_le ((h.located i).diam _ hy.1 _ hx.1)

theorem tiles_cover (h : Plan.Partition W S R a r δ) (ha : a < D.m/5) :
    ∀ y ∈ S, ∃ i, ∃ z ∈ (D.tiles h).piece i, D.Q.π z = y := by
  intro y hy
  obtain ⟨i,hi⟩ := h.cover y hy
  refine ⟨i,D.lift_point hi ?_⟩
  intro z hz
  exact (((h.located i).diam _ (W i).left _ hz).trans (h.size i)).trans_lt ha

theorem mark (h : Plan.Partition W S R a r δ) (ha : a < D.m/5)
    {x : A} {ε : ℝ} (hx : D.Q.π x ∈ thickening ε S) :
    Nonempty ((D.tiles h).Mark ε x) := by
  obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
  obtain ⟨i,z,hz,rfl⟩ := D.tiles_cover h ha y hy
  obtain ⟨l,hl⟩ := D.approx x z ε hxy
  exact ⟨⟨i,l,z,hz,hl.le⟩⟩

/-- Occupied walks stay close to S both at their endpoints and along
each occupied step. No topological conclusion is supplied as an input. -/
inductive Walks {J : Type*} {Γ : AddSubgroup B} (ι : B →+ A) (S : Set T)
    (ε : ℝ) (d : J → B) (σ : Mask ((B ⧸ Γ) × J)) : Λ → Prop where
  | single (x y : B) (p : Steps Γ d σ x y) (hx : D.Q.π (ι x) ∈ thickening ε S)
      (t : Λ) (he : ι y = ι x + t) : Walks ι S ε d σ t
  | join {t u : Λ} : Walks ι S ε d σ t → Walks ι S ε d σ u → Walks ι S ε d σ (t+u)

variable {D}

theorem Walks.family {J : Type*} {Γ : AddSubgroup B} {ι : B →+ A} {ε : ℝ}
    {d : J → B} {σ : Mask ((B ⧸ Γ) × J)} {t : Λ}
    (p : D.Walks ι S ε d σ t) (h : Plan.Partition W S R a r δ) (ha : a < D.m/5) :
    (D.tiles h).Family ι ε d σ t := by
  induction p with
  | single x y hp hx t he => exact .single x y hp (D.mark h ha hx) t he
  | join _ _ h₁ h₂ => exact .join h₁ h₂

variable (D)

/-- The input supplied by being in the limiting support family. B is
the underlying lattice, typically ℤ³, and J its step labels. -/
def Limit (B J : Type*) [AddCommGroup B] (S : Set T) (P : Λ → Prop) :=
  ∀ ε > 0, ∃ (Γ : AddSubgroup B) (ι : B →+ A) (d : J → B)
    (σ : Mask ((B ⧸ Γ) × J)) (t : Λ),
    D.Walks ι S ε d σ t ∧ D.χ t ≠ 0 ∧ (∀ u, D.χ u = D.χ t → P u) ∧
    (∀ i, ‖ι (d i)‖ ≤ ε) ∧
    ∀ x i, σ (proj Γ x,i) = true →
      D.Q.π (ι x) ∈ thickening ε S ∧ D.Q.π (ι (x+d i)) ∈ thickening ε S

variable {D} {P : Λ → Prop} {J : Type*}

theorem Limit.crossings (hl : D.Limit B J S P) (h : Plan.Partition W S R a r δ) (ha : a < D.m/5)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (Γ : AddSubgroup B) (ι : B →+ A) (d : J → B)
      (σ : Mask ((B ⧸ Γ) × J)) (t : Λ),
      (D.tiles h).Near ι ε d σ ∧ (D.tiles h).Family ι ε d σ t ∧
      D.χ t ≠ 0 ∧ (∀ u, D.χ u = D.χ t → P u) := by
  obtain ⟨Γ,ι,d,σ,t,p,hn,hp,hm,hc⟩ := hl ε he
  exact ⟨Γ,ι,d,σ,t,⟨he.le,hm,fun x i hi =>
    ⟨D.mark h ha (hc x i hi).1,D.mark h ha (hc x i hi).2⟩⟩,p.family h ha,hn,hp⟩

variable [Fintype H]

/-- The diameter sum of the actual partition, with no assumed rate,
is at least the period minimum up to the finite-rank cell error. -/
theorem Limit.diameter [Fintype I] (hl : D.Limit B J S P)
    (h : Plan.Partition W S R a r δ) (ha : a < D.m/5) (ha' : 0 ≤ a)
    {k : ℕ} (hk : Fintype.card H ≤ 2^k) {L : ℝ} (hm : ∀ t, P t → L ≤ ‖(t:A)‖) :
    L ≤ (∑ i, dist (W i).p (W i).q) + k*a := by
  by_contra! hh
  let g := L - ((∑ i, dist (W i).p (W i).q) + k*a)
  let b := (Fintype.card I:ℝ)+k+1
  have hg : 0 < g := sub_pos.mpr hh
  have hb : 0 < b := by unfold b; positivity
  let ε := g/(8*b)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨Γ,ι,d,σ,t,hn,hp,_,hpt⟩ := hl.crossings h ha he
  have hc := hp.cost hn hk (L:=L) (fun z hz => hm z (hpt z hz))
    (show 0 ≤ a+4*ε by positivity) (fun v => add_le_add (h.size v) le_rfl)
  change L ≤ (∑ i, dist (W i).p (W i).q) + _ + _ at hc
  have heq : 8*b*ε = g := by unfold ε; field_simp
  dsimp only [g,b] at heq hg
  linarith

/-- Existence of a fixed finite collection of band tests whose joint
price exceeds any prescribed exponent below the minimum. -/
theorem Limit.plan (hl : D.Limit B J S P) (N : Nets S) (hs : IsCompact S)
    {r a₀ L b : ℝ} (hr : 0 < r) (ha₀ : 0 < a₀) (harm : HasArm S r)
    {k : ℕ} (hk : Fintype.card H ≤ 2^k) (hm : ∀ t, P t → L ≤ ‖(t:A)‖) (hb : b < L) :
    ∃ (F : Finset (Set T)) (W : F → Plan T) (R : F → Set T) (a δ : ℝ),
      0 < a ∧ a ≤ a₀ ∧ Plan.Partition W S R a r δ ∧ b < Plan.totalCost W := by
  let ε := (L-b)/3
  have he : 0 < ε := by unfold ε; linarith
  let a := min (min (D.m/10) (r/2)) (min a₀ (ε/(k+1)))
  have hpos := D.pos
  have ha : 0 < a := by unfold a; positivity
  have ha₁ : a < D.m/5 := (min_le_of_left_le (min_le_left _ _)).trans_lt (by linarith)
  have ha₂ : a < r := (min_le_of_left_le (min_le_right _ _)).trans_lt (by linarith)
  have ha₃ : a ≤ a₀ := min_le_of_right_le (min_le_left _ _)
  have ha₄ : a ≤ ε/(k+1) := min_le_of_right_le (min_le_right _ _)
  have hka := (le_div_iff₀ (by positivity : 0 < (k:ℝ)+1)).mp ha₄
  obtain ⟨F,W,R,δ,h,hε⟩ := Plan.partition N hs ha ha₂ he (by
    intro x hx
    obtain ⟨U,hU,hc,ht,y,hy,hxy⟩ := harm x hx
    exact ⟨U,hU,hc,ht,y,hy,ha₂.trans_le hxy⟩)
  have hc := hl.diameter h ha₁ ha.le hk hm
  refine ⟨F,W,R,a,δ,ha,ha₃,h,?_⟩
  rw [Plan.totalCost,sum_sub_distrib]
  unfold ε at hka hε
  linarith

variable [ProperSpace A] [NormedSpace ℝ A] [StrictConvexSpace ℝ A]

/-- A fixed positive gain for supports at a prescribed distance from
all minimizing loops. The gain is uniform before the support, finite
nets and test bands have been chosen. -/
theorem strict_plan {D : Deck Λ T H} {P : Λ → Prop} {r ρ a₀ L : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (ha₀ : 0 < a₀)
    {k : ℕ} (hk : Fintype.card H ≤ 2^k) (hm : ∀ t, P t → L ≤ ‖(t:A)‖)
    (hL : L < 2 * D.m) :
    ∃ η > 0, ∀ S : Set T, D.Limit B J S P → Nets S → IsCompact S →
      HasArm S r → HasArm S ρ → Protrudes D.Q S ρ L P →
      ∃ (F : Finset (Set T)) (W : F → Plan T) (R : F → Set T) (a δ : ℝ),
        0 < a ∧ a ≤ a₀ ∧ Plan.Partition W S R a r δ ∧ L + η < Plan.totalCost W := by
  obtain ⟨γ,hγ,hg⟩ := Charts.strict_gain (T:=T) D.pos hL D.systole hρ P hm
  refine ⟨γ/4,by positivity,?_⟩
  intro S hl N hs harma harm hp
  let a := min (min (D.m/10) (r/2)) (min (min a₀ (ρ/2)) (γ/(2*(k+1))))
  have hpos := D.pos
  have ha : 0 < a := by unfold a; positivity
  have ha₁ : a < D.m/5 := (min_le_of_left_le (min_le_left _ _)).trans_lt (by linarith)
  have ha₂ : a < r := (min_le_of_left_le (min_le_right _ _)).trans_lt (by linarith)
  have ha₃ : a ≤ a₀ := min_le_of_right_le (min_le_of_left_le (min_le_left _ _))
  have ha₄ : a ≤ γ/(2*(k+1)) := min_le_of_right_le (min_le_right _ _)
  have ha₅ : a ≤ ρ/2 := min_le_of_right_le (min_le_of_left_le (min_le_right _ _))
  have hka := (le_div_iff₀ (by positivity : 0 < 2*((k:ℝ)+1))).mp ha₄
  obtain ⟨F,W,R,δ,h,hε⟩ := Plan.partition N hs ha ha₂
    (show 0 < γ/4 by positivity) (by
      intro x hx
      obtain ⟨U,hU,hc,ht,y,hy,hxy⟩ := harma x hx
      exact ⟨U,hU,hc,ht,y,hy,ha₂.trans_le hxy⟩)
  let ε := min (a/4) (γ/(16*((Fintype.card F:ℝ)+1)))
  have he : 0 < ε := by unfold ε; positivity
  have he₁ : ε ≤ a/4 := min_le_left _ _
  have he₂ : ε ≤ γ/(16*((Fintype.card F:ℝ)+1)) := min_le_right _ _
  have he₃ := (le_div_iff₀ (by positivity : 0 < 16*((Fintype.card F:ℝ)+1))).mp he₂
  obtain ⟨Γ,ι,d,σ,t,hn,hw,hne,hpt⟩ := hl.crossings h ha₁ he
  obtain ⟨s,hb,hres⟩ := hw.parity hn
  let C := D.tiles h
  have hc : (C.chart he.le).Covers D.Q S univ := by
    intro y hy
    obtain ⟨v,z,hz,heq⟩ := D.tiles_cover h ha₁ y hy
    exact ⟨v,mem_univ _,z,⟨z,hz,by simp [he.le]⟩,heq⟩
  have hD (v : F) : (C.chart he.le).D v ≤ 2*a := by
    change dist (W v).p (W v).q + 4*ε ≤ 2*a
    linarith [h.size v]
  have hcost := hg F (C.Port ε) H (C.net ε) (C.chart he.le) D.Q k hk
    (2*a) (by positivity) (by linarith) (by linarith) hD S univ hc harm hp s
    (subset_univ _) hb (hres.trans_ne hne) (fun z hz => hpt z (hz.trans hres))
  rw [Tiles.padded_total] at hcost
  change L+γ ≤ (∑ i, dist (W i).p (W i).q) + _ at hcost
  refine ⟨F,W,R,a,δ,ha,ha₃,h,?_⟩
  rw [Plan.totalCost,sum_sub_distrib]
  linarith

end Deck

/-- An observed support lies near the given limiting set. -/
def Window {V E : Type*} (G : Graph V E) (z : V → T) (S : Set T) (r δ : ℝ) (ω : Mask E) :=
  ∃ σ, Tracks G z S r δ ω σ

section Rates

variable {V E : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Fintype (E n)]
  [∀ n, DecidableEq (V n)] [∀ n, DecidableEq (E n)]
  (G : ∀ n, Graph (V n) (E n)) (z : ∀ n, V n → T)

def LocalRate (S : Set T) (r b : ℝ) :=
  ∃ δ > 0, ∀ᶠ n in atTop, (G n).prob (Window (G n) (z n) S r δ) ≤ scale b n

/-- The analytic requirements are local. All bands in this definition
are spatially separated by Plan.Partition.apart. The polynomial factor
includes the choices of two lattice endpoints. -/
def LocalInput (S : Set T) (r a₀ : ℝ) :=
  ∀ (F : Finset (Set T)) (W : F → Plan T) (R : F → Set T) (a δ : ℝ),
  0 < a → a ≤ a₀ → Plan.Partition W S R a r δ →
  ∃ (C : ℝ) (k : ℕ), ∀ᶠ n in atTop,
    let f := fun i => (W i).radial (z n)
    let P := fun i => (G n).onDis ((W i).core (z n) δ)
    (∀ e, 0 ≤ (G n).K e) ∧ Tiny (G n) (z n) δ ∧
    Separated (G n) (fun j => (Plan.test W f P j).event (G n)) (Plan.labels W) ∧
    ∃ B : ℝ, 0 ≤ B ∧ 1 ≤ 2*(C*n^k) ∧ (Fintype.card (V n):ℝ)^2 * B ≤ C*(n:ℝ)^k ∧
    ∀ j ∈ Plan.labels W, ∀ x y, (Plan.test W f P j).pair (G n) x y →
       (G n).covariance x y / 2 ≤ B * scale (f j.1 y-f j.1 x) n

theorem local_bound {S : Set T} {r a₀ b : ℝ} (h : LocalInput G z S r a₀)
    (hp : ∃ (F : Finset (Set T)) (W : F → Plan T) (R : F → Set T) (a δ : ℝ),
        0 < a ∧ a ≤ a₀ ∧ Plan.Partition W S R a r δ ∧ b < Plan.totalCost W) :
    LocalRate G z S r b := by
  obtain ⟨F,W,R,a,δ,ha,h₀,hw,hb⟩ := hp
  obtain ⟨C,k,hc⟩ := h F W R a δ ha h₀ hw
  refine ⟨δ,hw.pos,upper_rate W G (fun n => Window (G n) (z n) S r δ)
    (C:=C) (k:=k) ?_ hb⟩
  filter_upwards [hc] with n hn
  obtain ⟨hk,ht,hs,B,h₁,h₂,h₃,h₄⟩ := hn
  exact ⟨⟨fun i => (W i).radial (z n),fun i => (G n).onDis ((W i).core (z n) δ),
    B,hk,h₁,h₂,h₃,h₄,hs,fun _ hω => hw.good hω.choose_spec ht⟩⟩

variable [Fintype H] {D : Deck Λ T H} {P : Λ → Prop} {J : Type*}

theorem local_cost {S : Set T} {r a₀ L : ℝ} (hi : LocalInput G z S r a₀)
    (hl : D.Limit B J S P) (N : Nets S) (hs : IsCompact S)
    (hr : 0 < r) (ha₀ : 0 < a₀) (harm : HasArm S r)
    {k : ℕ} (hk : Fintype.card H ≤ 2^k) (hm : ∀ t, P t → L ≤ ‖(t:A)‖) :
    ∀ b < L, LocalRate G z S r b :=
  fun _ hb => local_bound G z hi (hl.plan N hs hr ha₀ harm hk hm hb)

variable [ProperSpace A] [NormedSpace ℝ A] [StrictConvexSpace ℝ A]

theorem local_strict {r ρ a₀ L : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (ha₀ : 0 < a₀)
    {k : ℕ} (hk : Fintype.card H ≤ 2^k) (hm : ∀ t, P t → L ≤ ‖(t:A)‖)
    (hL : L < 2 * D.m) :
    ∃ η > 0, ∀ S : Set T, D.Limit B J S P → Nets S → IsCompact S →
      HasArm S r → HasArm S ρ → Protrudes D.Q S ρ L P → LocalInput G z S r a₀ →
      LocalRate G z S r (L+η) := by
  obtain ⟨η,hη,hp⟩ := Deck.strict_plan (B:=B) (J:=J) hr hρ ha₀ hk hm hL
  exact ⟨η,hη,fun S hl N hs hx hy hz hi => local_bound G z hi (hp S hl N hs hx hy hz)⟩

end Rates
end IsingCost

#print axioms IsingCost.Deck.isometric
#print axioms IsingCost.Deck.tiles_cover
#print axioms IsingCost.Deck.Walks.family
#print axioms IsingCost.Deck.Limit.crossings
#print axioms IsingCost.Deck.Limit.diameter
#print axioms IsingCost.Deck.Limit.plan
#print axioms IsingCost.Deck.strict_plan
#print axioms IsingCost.local_bound
#print axioms IsingCost.local_cost
#print axioms IsingCost.local_strict
