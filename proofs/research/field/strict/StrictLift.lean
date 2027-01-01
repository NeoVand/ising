import StrictBody

/-! Strengthen CostPeriod so the visited points have one consistent
choice of lifts. Every pair cuts the same short polygon in two arcs.
Only the order of the chosen pair is forgotten. -/
open Finset
open scoped Classical
noncomputable section
namespace IsingCost
variable {V E H A : Type*} [AddCommGroup H] [NormedAddCommGroup A]

def Fits (t : A) (R : ℝ) (u : A) := ‖u‖ + ‖t-u‖ ≤ R

def Paired (t : A) (R : ℝ) (K : Set A) :=
  ∀ x ∈ K, ∀ y ∈ K, Fits t R (y-x) ∨ Fits t R (x-y)

namespace Charts
variable {G : Network V E H} {Λ : AddSubgroup A} (C : Charts G Λ)

def TraceLift (s : Finset E) (a b : V) (t : Λ) :=
  ∀ x ∈ C.piece a, ∀ y ∈ C.piece b,
  let T := (t:A)+y-x
  let R := G.cost C.D s + (C.D a + C.D b)/2
  ‖T‖ ≤ R ∧ ∃ K : Set A, (x ∈ K ∧ Paired T R K ∧ ∀ z ∈ K, Fits T R (z-x)) ∧
    ∀ v, v = a ∨ v = b ∨ v ∈ G.active s →
      ∃ z ∈ C.piece v, ∃ l : Λ, z+(l:A) ∈ K

theorem nil_lift (a : V) : C.TraceLift ∅ a a 0 := by
  intro x hx y hy
  simp only [AddSubgroup.coe_zero,zero_add,Network.cost,sum_empty,Network.active,image_empty,
    union_empty,notMem_empty,or_false,or_self]
  have hk := C.diam a x hx y hy
  rw [show (C.D a+C.D a)/2 = C.D a by ring]
  refine ⟨hk,{x},by simp [Paired,Fits,hk],?_⟩
  intro v he
  subst v
  exact ⟨x,hx,0,by simp⟩

theorem Link.lift_prepend {C : Charts G Λ} {s : Finset E} {a b w : V} {e : E} {t : Λ}
    (q : C.Link e a w) (he : e ∉ s) (h : C.TraceLift s w b t) :
    C.TraceLift (insert e s) a b (q.t + t) := by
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
  obtain ⟨ht,K,⟨_,hp,hm⟩,hc⟩ := h q.y q.hy y hy
  have h₂ : ‖(q.x-x)+T‖ ≤ C.D a + R := (norm_add_le _ _).trans (add_le_add h₁ ht)
  let W := insert x ((fun z => z+(q.t:A)) '' K)
  have hnew (z : A) (hz : z ∈ W) : Fits ((q.x-x)+T) (C.D a + R) (z-x) := by
    rcases hz with rfl|⟨u,hu,rfl⟩
    · simpa [Fits] using h₂
    have heq : u+(q.t:A)-x = (q.x-x)+(u-q.y) := by rw [q.jump];abel
    rw [Fits,heq,add_sub_add_left_eq_sub]
    exact (add_le_add_left (norm_add_le _ _) _).trans
      (by rw [add_assoc];exact add_le_add h₁ (hm u hu))
  have hpair {u v : A} (hs : Fits T R (v-u)) :
      Fits ((q.x-x)+T) (C.D a + R) ((v+(q.t:A))-(u+(q.t:A))) := by
    rw [Fits,add_sub_add_right_eq_sub,add_sub_assoc]
    unfold Fits at hs
    linarith only [hs,h₁,norm_add_le (q.x-x) (T-(v-u))]
  refine ⟨h₂,W,⟨Set.mem_insert _ _,?_,hnew⟩,?_⟩
  · intro u hu v hv
    rcases hu with rfl|⟨w,hw,rfl⟩
    · exact Or.inl (hnew v hv)
    rcases hv with rfl|⟨z,hz,rfl⟩
    · exact Or.inr (hnew _ (Or.inr ⟨w,hw,rfl⟩))
    exact (hp w hw z hz).imp hpair hpair
  intro v hv
  rcases show v = a ∨ v = w ∨ v = b ∨ v ∈ G.active s by
    rcases hv with h|h|h
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · have k := q.touch v h
      tauto
    with rfl|hv
  · exact ⟨x,hx,0,by simp [W]⟩
  obtain ⟨z,hz,l,hl⟩ := hc v hv
  exact ⟨z,hz,l+q.t,Or.inr ⟨_,hl,by simp [add_assoc]⟩⟩

theorem route (s : Finset E) (a b : V)
    (h : G.boundary s = Network.delta a + Network.delta b) :
    ∃ r ⊆ s, G.boundary r = G.boundary s ∧
      ∃ t : Λ, C.χ t = G.residue r ∧ C.TraceLift r a b t := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases hab : a=b
    · subst b
      rw [Network.cancel] at h
      exact ⟨∅,empty_subset _,by rw [h]; simp [Network.boundary],0,
        by simp [Network.residue],C.nil_lift a⟩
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
    refine ⟨insert i r,insert_subset hi (hr.trans (erase_subset _ _)),?_,q.t+t,?_,q.lift_prepend hn h₂⟩
    · rw [← G.boundary_erase (mem_insert_self _ _),erase_insert hn,h₁,G.boundary_erase hi]
    · rw [map_add,q.sign,ht]
      unfold Network.residue
      rw [sum_insert hn]

def Lift (r : Finset E) (t : Λ) (x : A) :=
  C.χ t = G.residue r ∧ ‖(t:A)‖ ≤ G.cost C.D r ∧
  ∃ K : Set A, (x ∈ K ∧ Paired (t:A) (G.cost C.D r) K ∧
    ∀ z ∈ K, Fits (t:A) (G.cost C.D r) (z-x)) ∧
    ∀ v ∈ G.active r, ∃ z ∈ C.piece v, ∃ l : Λ, z+(l:A) ∈ K

theorem close_lift {s : Finset E} (hs : G.boundary s = 0) (hne : s.Nonempty) :
    ∃ r ⊆ s, r.Nonempty ∧ G.boundary r = 0 ∧ ∃ t : Λ, ∃ x : A, C.Lift r t x := by
  obtain ⟨i,hi⟩ := hne
  let q := C.forward i
  obtain ⟨l,hl,hb,t,ht,hp⟩ := C.route (s.erase i) (G.v i) (G.u i) (G.remove_edge hs hi)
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
    obtain ⟨K,hK,hcov⟩ := p.2
    exact ⟨p.1,K,hK,fun v hv => hcov v (by have k := q.touch v hv; tauto)⟩

theorem one_lift {s : Finset E} (hr : G.Reduced s) (hs : G.boundary s = 0)
    (hn : s.Nonempty) {m : ℝ} (hm : ∀ t : Λ, t ≠ 0 → m ≤ ‖(t:A)‖)
    (hu : G.cost C.D s < 2*m) :
    ∃ t : Λ, ∃ x : A, C.Lift s t x := by
  obtain ⟨r,hsub,hne,hb,t,x,h⟩ := C.close_lift hs hn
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

end Charts
end IsingCost
#print axioms IsingCost.Charts.Link.lift_prepend
#print axioms IsingCost.Charts.one_lift
