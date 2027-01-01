import CloseWall

/-! Induced finite charts with arbitrary ambient edge labels. The
interior has exactly one representative of each live oriented bond,
including its coupling. -/
noncomputable section
namespace FieldGlue.Close
open Finset IsingCover FieldParity.Local Real
open scoped Classical
variable {V W E : Type} [Fintype V] [Fintype W] [Fintype E]
variable [DecidableEq V] [DecidableEq E] [DecidableEq W]
variable (G : Graph V E) (e : W ↪ V) (k : W → W → ℝ)

structure Patch (G : Graph V E) (e : W ↪ V) (k : W → W → ℝ) : Prop where
  matchK : ∀ u v i, G.K i ≠ 0 → G.src i = e u → G.dst i = e v → G.K i = k u v
  exactEdge : ∀ u v, k u v ≠ 0 → ∃! i, G.K i ≠ 0 ∧ G.src i = e u ∧ G.dst i = e v

def wall := univ.filter fun i => G.K i ≠ 0 ∧ ¬ (G.src i ∈ Set.range e ↔ G.dst i ∈ Set.range e)
def inner := univ.filter fun i => G.K i ≠ 0 ∧ G.src i ∈ Set.range e ∧ G.dst i ∈ Set.range e
def outer := univ.filter fun i => G.K i ≠ 0 ∧ G.src i ∉ Set.range e ∧ G.dst i ∉ Set.range e
def term (s : Spin V) (i : E) := interaction (G.K i) (s (G.src i)) (s (G.dst i))

omit [Fintype V] [DecidableEq W] [DecidableEq E] in
theorem separate : Disjoint (inner G e) (outer G e) :=
  disjoint_left.mpr fun _ hi hj => (mem_filter.mp hj).2.2.1 (mem_filter.mp hi).2.2.1

omit [Fintype V] [DecidableEq W] [DecidableEq E] in
theorem no_touch (i : E) (hi : i ∈ outer G e) (D : Finset W) :
    i ∈ keep G (D.map e) := by
  obtain ⟨_,_,ha,hb⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · intro h
    obtain ⟨u,_,he⟩ := mem_map.mp h
    exact ha ⟨u,he⟩
  · intro h
    obtain ⟨v,_,he⟩ := mem_map.mp h
    exact hb ⟨v,he⟩

def trimmed (D : Finset V) := onSet G (keep G D)

omit [DecidableEq W] in
theorem detached (s : Spin V) (D : Finset W) :
    (trimmed (off G (wall G e)) (D.map e)).weight s =
    (∏ v, field (G.h v) (s v)) *
      ((∏ i ∈ inner G e, term (trimmed G (D.map e)) s i) *
       ∏ i ∈ outer G e, term G s i) := by
  rw [Graph.weight]
  apply congrArg ((∏ v, field (G.h v) (s v)) * ·)
  change ∏ i, term (trimmed (off G (wall G e)) (D.map e)) s i = _
  rw [← prod_subset (subset_univ (inner G e ∪ outer G e)),prod_union (separate G e)]
  · apply congrArg₂ (· * ·)
    · apply prod_congr rfl
      intro i hi
      have hu := (mem_filter.mp hi).2.2
      have hx : i ∉ wall G e := fun h => (mem_filter.mp h).2.2 (iff_of_true hu.1 hu.2)
      have he : keep (off G (wall G e)) (D.map e) = keep G (D.map e) := rfl
      unfold term trimmed
      rw [he]
      simp [onSet,off,hx]
    · apply prod_congr rfl
      intro i hi
      have hu := (mem_filter.mp hi).2.2
      have hx : i ∉ wall G e := fun h => (mem_filter.mp h).2.2 (iff_of_false hu.1 hu.2)
      have hk : i ∈ keep (off G (wall G e)) (D.map e) := no_touch G e i hi D
      unfold term trimmed
      simp only [onSet,ite_eq_left hk]
      simp [off,onSet,hx]
  · intro i _ hi
    have hx : G.K i = 0 ∨ i ∈ wall G e := by
      by_contra! hn
      simp only [inner,outer,wall,mem_union,mem_filter,mem_univ,true_and] at hn hi
      tauto
    unfold trimmed term
    rcases hx with h|h <;> simp [onSet,off,h,interaction]

omit [Fintype V] [DecidableEq W] [DecidableEq E] in
theorem unchanged (s : Spin V) (t : Spin W) :
    (∏ i ∈ outer G e, term G (splice e t s) i) = ∏ i ∈ outer G e, term G s i := by
  apply prod_congr rfl
  intro i hi
  obtain ⟨_,_,ha,hb⟩ := mem_filter.mp hi
  change ¬∃ v, e v = G.src i at ha
  change ¬∃ v, e v = G.dst i at hb
  unfold term
  rw [splice,dite_eq_right ha,splice,dite_eq_right hb]

variable {G e k}

omit [Fintype V] in
theorem Patch.interior (P : Patch G e k) (h : ℝ) (s : Spin V) (D : Finset W) :
    (∏ i ∈ inner G e, term (trimmed G (D.map e)) s i) =
    ∏ p, term (trimmed (net h k) D) (s ∘ e) p := by
  symm
  let L := univ.filter fun p : W × W => k p.1 p.2 ≠ 0
  rw [← prod_subset (subset_univ L)]
  · have hL (p : W × W) (hp : p ∈ L) := P.exactEdge _ _ (mem_filter.mp hp).2
    refine prod_bij (fun p hp => (hL p hp).choose) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hk,hs,ht⟩ := (hL p hp).choose_spec.1
      exact mem_filter.mpr ⟨mem_univ _,hk,⟨_,hs.symm⟩,⟨_,ht.symm⟩⟩
    · intro p hp q hq he
      obtain ⟨_,hs,ht⟩ := (hL p hp).choose_spec.1
      obtain ⟨_,hs',ht'⟩ := (hL q hq).choose_spec.1
      rw [he] at hs ht
      exact Prod.ext (e.injective (hs.symm.trans hs')) (e.injective (ht.symm.trans ht'))
    · intro i hi
      obtain ⟨_,hk,⟨u,hs⟩,⟨v,ht⟩⟩ := mem_filter.mp hi
      have hp : (u,v) ∈ L := mem_filter.mpr ⟨mem_univ _,(P.matchK u v i hk hs.symm ht.symm) ▸ hk⟩
      exact ⟨(u,v),hp,((hL _ hp).choose_spec.2 i ⟨hk,hs.symm,ht.symm⟩).symm⟩
    · intro p hp
      obtain ⟨hk,hs,ht⟩ := (hL p hp).choose_spec.1
      have he := P.matchK _ _ _ hk hs ht
      simp only [term,trimmed,onSet,keep,mem_filter,mem_univ,true_and,hs,ht,mem_map',he,
        Function.comp_apply]
      rfl
  · intro p _ hp
    have he : k p.1 p.2 = 0 := by simpa [L] using hp
    simp [term,trimmed,onSet,net,he,interaction]

end FieldGlue.Close
#print axioms FieldGlue.Close.separate
#print axioms FieldGlue.Close.no_touch
#print axioms FieldGlue.Close.detached
#print axioms FieldGlue.Close.unchanged
#print axioms FieldGlue.Close.Patch.interior

