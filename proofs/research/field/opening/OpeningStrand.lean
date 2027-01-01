import OpeningFine

/-! Construct the repair masks from ordinary unit horizontal bonds on
the two rectangular faces. Endpoints may be anywhere inside the square.
The total number of used edges is bounded even if paths overlap. -/
noncomputable section
open IsingCover IsingCover.Graph FieldParity Finset
open scoped Classical
namespace Opening
variable {V E : Type*} {G : Graph V E} {z : V → ℤ} {g h : Mask E}
  {n : ℤ} {U T : Finset E} {x y u v : V} {l k W : ℕ}

def face (G : Graph V E) (z : V → ℤ) (g : Mask E) (n : ℤ) (i : E) :=
  g i = false ∧ z (G.src i) = z (G.dst i) ∧ (z (G.src i) = 0 ∨ z (G.src i) = n-1)

def onSet (T : Finset E) : Mask E := fun i => decide (i ∈ T)

theorem Path.enlarge (P : Path G (onSet T) u v) (he : T ⊆ U) :
    Path G (onSet U) u v := by
  obtain ⟨_,w⟩ := P
  induction w with
  | nil => exact ⟨_,Walk.nil _⟩
  | edge i hi => exact ⟨_,Walk.edge i (decide_eq_true (he (of_decide_eq_true hi)))⟩
  | rev _ ih => exact ⟨_,ih.choose_spec.rev⟩
  | join _ _ ih ik => exact ⟨_,ih.choose_spec.join ik.choose_spec⟩

theorem Path.concat (P : Path G h u x) (Q : Path G h x v) : Path G h u v :=
  ⟨_,P.choose_spec.join Q.choose_spec⟩

def Strand (G : Graph V E) (z : V → ℤ) (g : Mask E) (n : ℤ) (x u : V) (l : ℕ) :=
  ∃ T : Finset E, T.card ≤ l ∧ Path G (onSet T) x u ∧
    ∀ i ∈ T, face G z g n i ∧ Path G (onSet T) (G.src i) u

def Side (G : Graph V E) (z : V → ℤ) (g : Mask E) (n : ℤ) (x y : V) :=
  ∃ i, face G z g n i ∧ G.src i = x ∧ G.dst i = y

theorem Side.single (H : Side G z g n x y) :
    Strand G z g n x y 1 ∧ Strand G z g n y x 1 := by
  obtain ⟨i,hi,rfl,rfl⟩ := H
  have e : G.Walk (untwisted E) (onSet {i}) (G.src i) (G.dst i) false :=
    Walk.edge i (by simp [onSet])
  constructor
  · refine ⟨{i},by simp,⟨_,e⟩,fun j hj => ?_⟩
    rw [mem_singleton.mp hj]
    exact ⟨hi,_,e⟩
  · refine ⟨{i},by simp,⟨_,e.rev⟩,fun j hj => ?_⟩
    rw [mem_singleton.mp hj]
    exact ⟨hi,_,Walk.nil _⟩

theorem Strand.zero (x : V) : Strand G z g n x x 0 :=
  ⟨∅,by simp,⟨_,Walk.nil _⟩,by simp⟩

theorem Strand.append (H : Strand G z g n x y l) (K : Strand G z g n y u k) :
    Strand G z g n x u (l+k) := by
  obtain ⟨T,ht,hx,hp⟩ := H
  obtain ⟨U,hu,hy,hq⟩ := K
  have hw : Path G (onSet (T ∪ U)) y u := hy.enlarge subset_union_right
  refine ⟨T ∪ U,(card_union_le _ _).trans (Nat.add_le_add ht hu),
    (hx.enlarge subset_union_left).concat hw,fun i hi => ?_⟩
  rcases mem_union.mp hi with hi|hi
  · exact ⟨(hp i hi).1,((hp i hi).2.enlarge subset_union_left).concat hw⟩
  · exact ⟨(hq i hi).1,(hq i hi).2.enlarge subset_union_right⟩

theorem straight (p : ℤ → V)
    (H : ∀ j : ℤ, j.natAbs ≤ W → (j+1).natAbs ≤ W → Side G z g n (p j) (p (j+1)))
    (j : ℤ) (hj : j.natAbs ≤ W) : Strand G z g n (p j) (p 0) j.natAbs := by
  induction j using Int.induction_on with
  | zero => exact Strand.zero _
  | succ i ih =>
    have hp := (H i (by omega) hj).single.2.append (ih (by omega))
    rw [show ((i:ℤ)+1).natAbs = 1+(i:ℤ).natAbs by omega]
    exact hp
  | pred i ih =>
    have hh := H (-(i:ℤ)-1) hj (by omega)
    rw [sub_add_cancel] at hh
    have hp := hh.single.1.append (ih (by omega))
    rw [show (-(i:ℤ)-1).natAbs = 1+ (-(i:ℤ)).natAbs by omega]
    exact hp

structure Frame (G : Graph V E) (z : V → ℤ) (g : Mask E) (n : ℤ) (u : V) (W : ℕ) where
  atSite : ℤ → ℤ → V
  origin : atSite 0 0 = u
  axis : ∀ i j : ℤ, i.natAbs ≤ W → (i+1).natAbs ≤ W → j.natAbs ≤ W →
    Side G z g n (atSite i j) (atSite (i+1) j)
  vertical : ∀ j : ℤ, j.natAbs ≤ W → (j+1).natAbs ≤ W →
    Side G z g n (atSite 0 j) (atSite 0 (j+1))

def Frame.contains (F : Frame G z g n u W) (x : V) :=
  ∃ i j : ℤ, i.natAbs ≤ W ∧ j.natAbs ≤ W ∧ F.atSite i j = x

theorem Frame.strand (F : Frame G z g n u W) (hx : F.contains x) :
    Strand G z g n x u (2*W) := by
  obtain ⟨i,j,hi,hj,rfl⟩ := hx
  have hp := straight (fun a => F.atSite a j) (fun a ha hb => F.axis a j ha hb hj) i hi
  have hq := straight (F.atSite 0) F.vertical j hj
  rw [F.origin] at hq
  obtain ⟨T,hT,h⟩ := hp.append hq
  exact ⟨T,by omega,h⟩

end Opening
#print axioms Opening.Path.enlarge
#print axioms Opening.Path.concat
#print axioms Opening.Side.single
#print axioms Opening.Strand.zero
#print axioms Opening.Strand.append
#print axioms Opening.straight
#print axioms Opening.Frame.strand
