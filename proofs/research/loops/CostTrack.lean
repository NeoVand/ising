import CostStrict
import Cover

/-!
# Projecting occupied lattice walks onto small connected pieces

Use slightly enlarged pieces when tracing a walk. Even infinitely many
candidate ports cause no difficulty. The parity reduction acts on the
finite set actually traversed. Its cost overhead from enlargement is
charged only once per piece and at most d additional times.
-/

open IsingCover IsingCover.Periodic Finset
open scoped Classical
noncomputable section
namespace IsingCost
variable {A B V E H I : Type*} [NormedAddCommGroup A] [AddCommGroup B] [AddCommGroup H]

namespace Network

def xorSet (s t : Finset E) := (s \ t) ∪ (t \ s)

theorem xor_sum {M : Type*} [AddCommGroup M] (f : E → M) (h : ∀ e, f e + f e = 0)
    (s t : Finset E) :
    ∑ e ∈ xorSet s t, f e = (∑ e ∈ s, f e) + ∑ e ∈ t, f e := by
  have hd : Disjoint (s \ t) (t \ s) := by
    rw [disjoint_left]
    exact fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  have hs : s \ t = s \ (s ∩ t) := by ext; simp
  have ht : t \ s = t \ (s ∩ t) := by ext; simp
  have hi : ∑ e ∈ s ∩ t, f e + ∑ e ∈ s ∩ t, f e = 0 := by
    rw [← sum_add_distrib]
    exact sum_eq_zero (fun e _ => h e)
  unfold xorSet
  rw [sum_union hd,hs,ht,sum_sdiff_eq_sub inter_subset_left,sum_sdiff_eq_sub inter_subset_right,
    sub_add_sub_comm,hi,sub_zero]

variable (G : Network V E H)
theorem boundary_xor (s t : Finset E) :
    G.boundary (xorSet s t) = G.boundary s + G.boundary t := by
  apply xor_sum
  intro i
  unfold incidence
  rw [add_add_add_comm,cancel,cancel,add_zero]

theorem residue_xor (s t : Finset E) :
    G.residue (xorSet s t) = G.residue s + G.residue t :=
  xor_sum G.h G.twice s t

end Network

/-- A finite cover in the universal space with a binary period map. -/
structure Tiles (V : Type*) (Λ : AddSubgroup A) (H : Type*) [AddCommGroup H] where
  χ : Λ →+ H
  twice : ∀ t, χ t + χ t = 0
  piece : V → Set A
  D : V → ℝ
  nonneg : ∀ i, 0 ≤ D i
  diam : ∀ i, ∀ x ∈ piece i, ∀ y ∈ piece i, ‖y-x‖ ≤ D i

namespace Tiles

variable {Λ : AddSubgroup A} (C : Tiles V Λ H)

/-- Point inside a piece enlarged by two units of tolerance. -/
def pad (δ : ℝ) (i : V) := {x : A | ∃ y ∈ C.piece i, ‖x-y‖ ≤ 2*δ}

structure Port (δ : ℝ) where
  i : V
  j : V
  x : A
  t : Λ
  hi : x ∈ C.pad δ i
  hj : x-t ∈ C.pad δ j

def net (δ : ℝ) : Network V (C.Port δ) H where
  u := Port.i
  v := Port.j
  h e := C.χ e.t
  twice e := C.twice e.t

def chart {δ : ℝ} (hδ : 0 ≤ δ) : Charts (C.net δ) Λ where
  χ := C.χ
  piece := C.pad δ
  D v := C.D v + 4*δ
  nonneg v := add_nonneg (C.nonneg v) (by positivity)
  diam := by
    rintro i x ⟨u,hu,hx⟩ y ⟨v,hv,hy⟩
    have h := dist_triangle4 y v u x
    rw [dist_comm u x] at h
    simp only [dist_eq_norm] at h
    linarith [C.diam _ _ hu _ hv]
  port e := ⟨e.x,e.hi,e.x-e.t,e.hj,e.t,by abel,rfl⟩

/-- Local coordinates for a point of the observed support. -/
structure Mark (δ : ℝ) (x : A) where
  i : V
  l : Λ
  z : A
  hz : z ∈ C.piece i
  close : ‖x-(l:A)-z‖ ≤ δ

variable {C} {x y z : A} {δ : ℝ}

def Mark.shift (p : C.Mark δ x) (t : Λ) : C.Mark δ (x+t) where
  i := p.i
  l := p.l+t
  z := p.z
  hz := p.hz
  close := by
    rw [AddSubgroup.coe_add,add_sub_add_right_eq_sub]
    exact p.close

def Mark.Joins (p : C.Mark δ x) (q : C.Mark δ y) :=
  ∃ s : Finset (C.Port δ),
    (C.net δ).boundary s = Network.delta p.i + Network.delta q.i ∧
    (C.net δ).residue s = C.χ (q.l-p.l)

theorem Mark.step (p : C.Mark δ x) (q : C.Mark δ y) (h : ‖x-y‖ ≤ δ) : p.Joins q := by
  have hi : x-p.l ∈ C.pad δ p.i := ⟨p.z,p.hz,by linarith [p.close,norm_nonneg (x-y)]⟩
  have hj : x-p.l-((q.l-p.l:Λ):A) ∈ C.pad δ q.i := by
    refine ⟨q.z,q.hz,?_⟩
    rw [AddSubgroup.coe_sub,show x-(p.l:A)-((q.l:A)-p.l)-q.z = (x-y)+(y-q.l-q.z) by abel]
    exact (norm_add_le _ _).trans (by linarith [q.close])
  let e : C.Port δ := ⟨p.i,q.i,x-p.l,q.l-p.l,hi,hj⟩
  refine ⟨{e},?_,?_⟩
  · rw [Network.boundary,sum_singleton]
    rfl
  · rw [Network.residue,sum_singleton]
    rfl

theorem Mark.Joins.rev {p : C.Mark δ x} {q : C.Mark δ y} (h : p.Joins q) : q.Joins p := by
  obtain ⟨s,hb,hr⟩ := h
  refine ⟨s,by rw [hb,add_comm],?_⟩
  rw [hr,← neg_sub q.l p.l,map_neg]
  exact (neg_eq_of_add_eq_zero_left (C.twice _)).symm

theorem Mark.Joins.trans {p : C.Mark δ x} {q : C.Mark δ y} {r : C.Mark δ z}
    (h : p.Joins q) (k : q.Joins r) : p.Joins r := by
  obtain ⟨s,hb,hr⟩ := h
  obtain ⟨t,hb',hr'⟩ := k
  refine ⟨Network.xorSet s t,?_,?_⟩
  · rw [Network.boundary_xor,hb,hb',add_assoc,← add_assoc (Network.delta q.i),
      Network.cancel,zero_add]
  · rw [Network.residue_xor,hr,hr',← map_add]
    congr 1
    abel

variable (C) {Γ : AddSubgroup B} {d : I → B} {ω : Mask ((B ⧸ Γ) × I)}

/-- It suffices to have nearby pieces at occupied endpoints and a small
mesh. The mask may be restricted to the chosen walks. -/
structure Near (ι : B →+ A) (δ : ℝ) (d : I → B) (ω : Mask ((B ⧸ Γ) × I)) : Prop where
  nonneg : 0 ≤ δ
  mesh : ∀ i, ‖ι (d i)‖ ≤ δ
  ends : ∀ b i, ω (proj Γ b,i) = true →
    Nonempty (C.Mark δ (ι b)) ∧ Nonempty (C.Mark δ (ι (b+d i)))

variable {C} {ι : B →+ A}

theorem Near.trace (h : C.Near ι δ d ω) {a b : B} (p : Steps Γ d ω a b) :
    (Nonempty (C.Mark δ (ι a)) ↔ Nonempty (C.Mark δ (ι b))) ∧
    ∀ (x : C.Mark δ (ι a)) (y : C.Mark δ (ι b)), x.Joins y := by
  induction p with
  | nil =>
    exact ⟨Iff.rfl,fun x y => x.step y (by simpa using h.nonneg)⟩
  | edge z i hi =>
    obtain ⟨u,v⟩ := h.ends z i hi
    refine ⟨iff_of_true u v,fun x y => x.step y ?_⟩
    simpa [map_add] using h.mesh i
  | rev _ ih => exact ⟨ih.1.symm,fun x y => (ih.2 y x).rev⟩
  | join _ _ ih ij =>
    refine ⟨ih.1.trans ij.1,?_⟩
    intro x y
    obtain ⟨w⟩ := ih.1.mp ⟨x⟩
    exact (ih.2 x w).trans (ij.2 w y)

/-- A family records walks by their *actual* displacements in the
universal lattice. The shifts are summed before applying the character. -/
inductive Family (C : Tiles V Λ H) (ι : B →+ A) (δ : ℝ)
    (d : I → B) (ω : Mask ((B ⧸ Γ) × I)) : Λ → Prop where
  | single (a b : B) (p : Steps Γ d ω a b) (ha : Nonempty (C.Mark δ (ι a)))
      (t : Λ) (h : ι b = ι a + t) : Family C ι δ d ω t
  | join {t u : Λ} : Family C ι δ d ω t → Family C ι δ d ω u → Family C ι δ d ω (t+u)

theorem Family.parity {t : Λ} (h : C.Near ι δ d ω) (p : C.Family ι δ d ω t) :
    ∃ s : Finset (C.Port δ), (C.net δ).boundary s = 0 ∧ (C.net δ).residue s = C.χ t := by
  induction p with
  | single a b p ha t he =>
    obtain ⟨x⟩ := ha
    have ht := (h.trace p).2
    rw [he] at ht
    obtain ⟨s,hb,hr⟩ := ht x (x.shift t)
    refine ⟨s,hb.trans (Network.cancel _),?_⟩
    simpa [Mark.shift] using hr
  | join _ _ ih ij =>
    obtain ⟨s,hb,hr⟩ := ih
    obtain ⟨t,hb',hr'⟩ := ij
    exact ⟨Network.xorSet s t,by rw [Network.boundary_xor,hb,hb',add_zero],
      by rw [Network.residue_xor,hr,hr',map_add]⟩

variable [Fintype H] [Fintype V]

omit [Fintype H] in
theorem padded_total (hδ : 0 ≤ δ) :
    ∑ i, (C.chart hδ).D i = ∑ i, C.D i + (Fintype.card V : ℝ) * (4*δ) := by
  simp [chart,sum_add_distrib]

/-- The deterministic bound on all component diameters. The errors are
rank times the grid diameter, plus an arbitrarily small padding loss. -/
theorem Family.cost {t : Λ} (h : C.Near ι δ d ω) (p : C.Family ι δ d ω t)
    {k : ℕ} (hk : Fintype.card H ≤ 2^k)
    {L a : ℝ} (hL : ∀ z : Λ, C.χ z = C.χ t → L ≤ ‖(z:A)‖)
    (ha : 0 ≤ a) (hD : ∀ v, C.D v + 4*δ ≤ a) :
    L ≤ (∑ i, C.D i) + Fintype.card V * (4*δ) + k*a := by
  obtain ⟨s,hb,hr⟩ := p.parity h
  obtain ⟨r,_,_,_,_,hc,z,hz,hn⟩ := (C.chart h.nonneg).recover hk hb ha hD
  have hu : (∑ i ∈ (C.net δ).active r, (C.chart h.nonneg).D i) ≤
      ∑ i, (C.chart h.nonneg).D i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (C.chart h.nonneg).nonneg i)
  rw [← padded_total (C:=C) h.nonneg]
  exact ((hL z (hz.trans hr)).trans hn).trans (hc.trans (add_le_add hu le_rfl))

variable {T : Type*} [MetricSpace T] [ProperSpace A] [NormedSpace ℝ A] [StrictConvexSpace ℝ A]

/-- Strict gain uniform over all walks, layouts and meshes. The order of
choices is radius, slack, cell diameter, then padding. -/
theorem off_cost (Q : Projection Λ T) {m L ρ : ℝ} (hm : 0 < m) (hL : L < 2*m)
    (hs : ∀ t : Λ, t ≠ 0 → m ≤ ‖(t:A)‖) (hρ : 0 < ρ)
    (P : Λ → Prop) (hmin : ∀ t, P t → L ≤ ‖(t:A)‖) :
    ∃ η > 0, ∀ (C : Tiles V Λ H) (δ : ℝ) (d : I → B) (ω : Mask ((B ⧸ Γ) × I))
      (ι : B →+ A) (t : Λ) (k : ℕ) (a : ℝ) (S : Set T),
      C.Near ι δ d ω → C.Family ι δ d ω t → C.χ t ≠ 0 →
      (∀ z, C.χ z = C.χ t → P z) → Fintype.card H ≤ 2^k →
      0 ≤ a → a ≤ ρ → k*a ≤ η → (∀ v, C.D v + 4*δ ≤ a) →
      (Fintype.card V:ℝ) * (4*δ) ≤ η/2 →
      (∀ y ∈ S, ∃ v, ∃ z ∈ C.piece v, Q.π z = y) → HasArm S ρ → Protrudes Q S ρ L P →
      L+η/2 ≤ ∑ i, C.D i := by
  obtain ⟨η,hη,hg⟩ := Charts.strict_gain (T:=T) hm hL hs hρ P hmin
  refine ⟨η,hη,?_⟩
  intro C δ d ω ι t k a S h p hne hP hk ha har hka hD hv hcov harm hpro
  obtain ⟨s,hb,hr⟩ := p.parity h
  have hc : (C.chart h.nonneg).Covers Q S univ := by
    intro y hy
    obtain ⟨v,z,hz,he⟩ := hcov y hy
    exact ⟨v,mem_univ v,z,⟨z,hz,by simp [h.nonneg]⟩,he⟩
  have hf := hg V (C.Port δ) H (C.net δ) (C.chart h.nonneg) Q k hk a ha har hka hD
    S univ hc harm hpro s (subset_univ _) hb (by rwa [hr]) (fun z hz => hP z (hz.trans hr))
  rw [padded_total] at hf
  linarith

end Tiles
end IsingCost

#print axioms IsingCost.Network.boundary_xor
#print axioms IsingCost.Network.residue_xor
#print axioms IsingCost.Tiles.Mark.step
#print axioms IsingCost.Tiles.Near.trace
#print axioms IsingCost.Tiles.Family.parity
#print axioms IsingCost.Tiles.Family.cost
#print axioms IsingCost.Tiles.off_cost
