import CostParity
import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# From parity edges to a lifted polygon

The two representatives of a face port differ by a lattice period.
A trail joining two pieces can be lifted, charging half the diameter
of each piece at every incident edge. Closing the trail removes all
endpoint allowances. The construction tracks a visit to every used
piece, which is essential for the strict off-minimizer bound.
-/

noncomputable section
open Finset
open scoped Classical
namespace IsingCost

variable {V E H A : Type*} [AddCommGroup H] [NormedAddCommGroup A]

structure Charts (G : Network V E H) (Λ : AddSubgroup A) where
  χ : Λ →+ H
  piece : V → Set A
  D : V → ℝ
  nonneg : ∀ v, 0 ≤ D v
  diam : ∀ v, ∀ x ∈ piece v, ∀ y ∈ piece v, ‖y-x‖ ≤ D v
  port : ∀ e, ∃ x ∈ piece (G.u e), ∃ y ∈ piece (G.v e),
    ∃ t : Λ, (t:A) = x-y ∧ χ t = G.h e

namespace Charts
variable {G : Network V E H} {Λ : AddSubgroup A} (C : Charts G Λ)

/-- The point z shifted into the current lift has detour length at most R. -/
def Visits (x T : A) (R : ℝ) (v : V) :=
  ∃ z ∈ C.piece v, ∃ l : Λ, ‖z+(l:A)-x‖ + ‖T-(z+(l:A)-x)‖ ≤ R

def Reach (s : Finset E) (a b : V) (t : Λ) :=
  ∀ x ∈ C.piece a, ∀ y ∈ C.piece b,
  let T := (t:A)+y-x
  let R := G.cost C.D s + (C.D a + C.D b)/2
  ‖T‖ ≤ R ∧ ∀ v, v = a ∨ v = b ∨ v ∈ G.active s → C.Visits x T R v

theorem here {x T : A} {R : ℝ} {v : V} (hx : x ∈ C.piece v) (h : ‖T‖ ≤ R) :
    C.Visits x T R v := by
  exact ⟨x,hx,0,by simpa using h⟩

theorem reach_empty (a : V) : C.Reach ∅ a a 0 := by
  intro x hx y hy
  simp only [AddSubgroup.coe_zero,zero_add,Network.cost,sum_empty,Network.active,image_empty,
    union_empty,notMem_empty,or_false,or_self]
  have hk := C.diam a x hx y hy
  have hr : (C.D a + C.D a)/2 = C.D a := by ring
  rw [hr]
  exact ⟨hk,fun _ he => by subst_vars; exact C.here hx hk⟩

/-- One oriented crossing from a to b. -/
structure Link (e : E) (a b : V) where
  ends : (G.u e = a ∧ G.v e = b) ∨ (G.u e = b ∧ G.v e = a)
  x : A
  y : A
  hx : x ∈ C.piece a
  hy : y ∈ C.piece b
  t : Λ
  jump : (t:A) = x-y
  sign : C.χ t = G.h e

def forward (e : E) : C.Link e (G.u e) (G.v e) := by
  choose x hx y hy t ht hs using C.port
  exact ⟨.inl ⟨rfl,rfl⟩,x e,y e,hx e,hy e,t e,ht e,hs e⟩

variable {C} {s : Finset E} {a b w : V} {e : E} {t : Λ}

def Link.rev (q : C.Link e a b) : C.Link e b a where
  ends := q.ends.symm
  x := q.y
  y := q.x
  hx := q.hy
  hy := q.hx
  t := -q.t
  jump := by rw [AddSubgroup.coe_neg,q.jump,neg_sub]
  sign := by
    rw [map_neg,q.sign]
    exact neg_eq_of_add_eq_zero_left (G.twice e)

theorem Link.fee (q : C.Link e a b) : G.fee C.D e = (C.D a + C.D b)/2 := by
  unfold Network.fee
  rcases q.ends with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k]
  rw [add_comm]

theorem Link.inc (q : C.Link e a b) :
    G.incidence e = Network.delta a + Network.delta b := by
  unfold Network.incidence
  rcases q.ends with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k]
  rw [add_comm]

theorem Link.touch (q : C.Link e a b) (v : V)
    (h : v ∈ G.active (insert e s)) : v = a ∨ v = b ∨ v ∈ G.active s := by
  obtain ⟨j,hj,hv⟩ := G.mem_active.mp h
  rcases mem_insert.mp hj with rfl|hj
  · rcases q.ends with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k] at hv <;> tauto
  exact .inr (.inr (G.mem_active.mpr ⟨j,hj,hv⟩))

theorem Link.prepend (q : C.Link e a w) (he : e ∉ s) (h : C.Reach s w b t) :
    C.Reach (insert e s) a b (q.t + t) := by
  intro x hx y hy
  dsimp only
  let T := (t:A)+y-q.y
  let R := G.cost C.D s + (C.D w + C.D b)/2
  have hR : G.cost C.D (insert e s) + (C.D a+C.D b)/2 = C.D a + R := by
    unfold Network.cost
    rw [sum_insert he,q.fee]
    dsimp [R,Network.cost]
    ring
  have hT : ((q.t+t : Λ):A)+y-x = (q.x-x)+T := by
    rw [AddSubgroup.coe_add,q.jump]
    dsimp [T]
    abel
  rw [hR,hT]
  have h₁ := C.diam a x hx q.x q.hx
  obtain ⟨ht,hp⟩ := h q.y q.hy y hy
  have h₂ : ‖(q.x-x)+T‖ ≤ C.D a + R := (norm_add_le _ _).trans (add_le_add h₁ ht)
  refine ⟨h₂,?_⟩
  intro v hv
  rcases show v = a ∨ v = w ∨ v = b ∨ v ∈ G.active s by
    rcases hv with h|h|h
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · have k := q.touch v h
      tauto
    with rfl|hv
  · exact C.here hx h₂
  obtain ⟨z,hz,l,hl⟩ := hp v hv
  refine ⟨z,hz,l+q.t,?_⟩
  have heq : z+((l+q.t : Λ):A)-x = (q.x-x)+(z+(l:A)-q.y) := by
    rw [AddSubgroup.coe_add,q.jump]
    abel
  rw [heq,add_sub_add_left_eq_sub]
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  rw [add_assoc]
  exact add_le_add h₁ hl

variable (C)

theorem orient (e : E) (h : G.u e = a ∨ G.v e = a) : ∃ w, Nonempty (C.Link e a w) := by
  rcases h with h|h
  · subst a
    exact ⟨_,⟨C.forward e⟩⟩
  · subst a
    exact ⟨_,⟨(C.forward e).rev⟩⟩

/-- Follow unused incident edges until the other odd vertex is reached.
The remaining edges are allowed to contain further cycles. -/
theorem extract (s : Finset E) (a b : V)
    (h : G.boundary s = Network.delta a + Network.delta b) :
    ∃ r ⊆ s, G.boundary r = G.boundary s ∧
      ∃ t : Λ, C.χ t = G.residue r ∧ C.Reach r a b t := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases hab : a=b
    · subst b
      rw [Network.cancel] at h
      exact ⟨∅,empty_subset _,by rw [h]; simp [Network.boundary],0,
        by simp [Network.residue],C.reach_empty a⟩
    obtain ⟨i,hi,hv⟩ := G.incident h hab
    obtain ⟨j,⟨q⟩⟩ := C.orient i hv
    have h' : G.boundary (s.erase i) = Network.delta j + Network.delta b := by
      apply add_right_cancel (b:=G.incidence i)
      rw [G.boundary_erase hi,h,q.inc]
      rw [show Network.delta j + Network.delta b + (Network.delta a + Network.delta j)
          = Network.delta a + Network.delta b + (Network.delta j + Network.delta j) by abel,
        Network.cancel,add_zero]
    obtain ⟨r,hr,h₁,t,ht,h₂⟩ := ih _ (erase_ssubset hi) _ h'
    have hn : i ∉ r := fun k => (mem_erase.mp (hr k)).1 rfl
    refine ⟨insert i r,insert_subset hi (hr.trans (erase_subset _ _)),?_,q.t+t,?_,q.prepend hn h₂⟩
    · rw [← G.boundary_erase (mem_insert_self _ _),erase_insert hn,h₁,G.boundary_erase hi]
    · rw [map_add,q.sign,ht]
      unfold Network.residue
      rw [sum_insert hn]

def Polygon (r : Finset E) (t : Λ) (x : A) :=
  C.χ t = G.residue r ∧ ‖(t:A)‖ ≤ G.cost C.D r ∧
  ∀ v ∈ G.active r, C.Visits x t (G.cost C.D r) v

/-- Close a trail through a chosen edge. This is the actual displacement
bound in the ambient norm, without any endpoint loss. -/
theorem close {s : Finset E} (hs : G.boundary s = 0) (hne : s.Nonempty) :
    ∃ r ⊆ s, r.Nonempty ∧ G.boundary r = 0 ∧ ∃ t : Λ, ∃ x : A, C.Polygon r t x := by
  obtain ⟨i,hi⟩ := hne
  let q := C.forward i
  obtain ⟨l,hl,hb,t,ht,hp⟩ := C.extract (s.erase i) (G.v i) (G.u i) (G.remove_edge hs hi)
  have hn : i ∉ l := fun h => (mem_erase.mp (hl h)).1 rfl
  refine ⟨insert i l,insert_subset hi (hl.trans (erase_subset _ _)),insert_nonempty _ _,?_,
    t+q.t,q.y,?_,?_⟩
  · rw [← G.boundary_erase (mem_insert_self i l),erase_insert hn,hb,G.boundary_erase hi,hs]
  · rw [map_add,ht,q.sign,← G.residue_erase (mem_insert_self i l),erase_insert hn]
  · have p := hp q.y q.hy q.x q.hx
    dsimp only at p
    have hR : G.cost C.D (insert i l) = G.cost C.D l + (C.D (G.v i)+C.D (G.u i))/2 := by
      unfold Network.cost
      rw [sum_insert hn,q.fee]
      ring
    rw [hR,AddSubgroup.coe_add,q.jump,← add_sub_assoc]
    exact ⟨p.1,fun v hv => p.2 v (by have k := q.touch v hv; tauto)⟩

theorem residual {s r : Finset E} (hrs : r ⊆ s) (hne : r.Nonempty) :
    s \ r ⊂ s := by
  obtain ⟨e,he⟩ := hne
  exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hrs he))).2 he⟩

/-- A union of cycles has a representative period in the same mod-two
class with norm at most the total cost. -/
theorem realize (s : Finset E) (hs : G.boundary s = 0) :
    ∃ t : Λ, C.χ t = G.residue s ∧ ‖(t:A)‖ ≤ G.cost C.D s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · exact ⟨0,by simp [Network.residue],by simp [Network.cost]⟩
    obtain ⟨r,hr,hn,hb,t,x,ht,hk,_⟩ := C.close hs hne
    have hb' : G.boundary (s \ r) = 0 := by rw [G.sub_boundary hr,hb,hs,sub_zero]
    obtain ⟨z,hz,hc⟩ := ih _ (residual hr hn) hb'
    refine ⟨z+t,?_,?_⟩
    · rw [map_add,hz,ht,G.sub_residue hr,sub_add_cancel]
    · rw [AddSubgroup.coe_add]
      exact (norm_add_le _ _).trans ((add_le_add hc hk).trans_eq (sum_sdiff hr))

theorem systolic {s r : Finset E} (hr : G.Reduced s) (hrs : r ⊆ s)
    (hn : r.Nonempty) (hb : G.boundary r = 0)
    {m : ℝ} (hm : ∀ t : Λ, t ≠ 0 → m ≤ ‖(t:A)‖) : m ≤ G.cost C.D r := by
  obtain ⟨t,ht,h⟩ := C.realize _ hb
  have ht0 : t ≠ 0 := by
    intro he
    rw [he,map_zero] at ht
    exact hn.ne_empty (hr r hrs hb ht.symm)
  exact (hm t ht0).trans h

/-- A reduced selection of cost below twice the systole is a single
polygon. Every active component has a visit on that same polygon. -/
theorem one_polygon {s : Finset E} (hr : G.Reduced s) (hs : G.boundary s = 0)
    (hn : s.Nonempty) {m : ℝ} (hm : ∀ t : Λ, t ≠ 0 → m ≤ ‖(t:A)‖)
    (hu : G.cost C.D s < 2*m) :
    ∃ t : Λ, ∃ x : A, C.Polygon s t x := by
  obtain ⟨r,hsub,hne,hb,t,x,h⟩ := C.close hs hn
  suffices r = s by subst r; exact ⟨t,x,h⟩
  by_contra hne'
  have hex : (s \ r).Nonempty := by
    rw [sdiff_nonempty]
    exact fun h' => hne' (Subset.antisymm hsub h')
  have hb' : G.boundary (s \ r) = 0 := by rw [G.sub_boundary hsub,hs,hb,sub_zero]
  have h₁ := C.systolic hr hsub hne hb hm
  have h₂ := C.systolic hr sdiff_subset hex hb' hm
  have h₃ : G.cost C.D (s \ r) + G.cost C.D r = G.cost C.D s := sum_sdiff hsub
  linarith

/-- Compression and realization, without restrictions on the cut count. -/
theorem recover [Fintype H] {d : ℕ} (hd : Fintype.card H ≤ 2^d)
    {s : Finset E} (hs : G.boundary s = 0) {a : ℝ} (ha : 0 ≤ a) (hD : ∀ v, C.D v ≤ a) :
    ∃ r ⊆ s, G.Reduced r ∧ G.boundary r = 0 ∧ G.residue r = G.residue s ∧
      G.cost C.D r ≤ (∑ v ∈ G.active r, C.D v) + d*a ∧
      ∃ t : Λ, C.χ t = G.residue s ∧ ‖(t:A)‖ ≤ G.cost C.D r := by
  obtain ⟨r,hr,hb,hk,hred⟩ := G.reduce s
  rw [hs] at hb
  obtain ⟨t,ht,hc⟩ := C.realize r hb
  exact ⟨r,hr,hred,hb,hk,G.cost_bound hd hred hb ha hD,t,ht.trans hk,hc⟩

end Charts
end IsingCost

#print axioms IsingCost.Charts.Link.prepend
#print axioms IsingCost.Charts.extract
#print axioms IsingCost.Charts.close
#print axioms IsingCost.Charts.realize
#print axioms IsingCost.Charts.systolic
#print axioms IsingCost.Charts.one_polygon
#print axioms IsingCost.Charts.recover
