import OpeningGrowth

/-! Extract the ordinary states of a physical odd component. A repaired
component spans its whole support, including all the new bonds. -/
noncomputable section
open IsingCover IsingCover.Graph FieldParity Finset
open scoped Classical
namespace Opening
variable {V E : Type*} {G : Graph V E} {b : StateOn E} {a : Config V E}
  {u v r : V} {f h q : Mask E}

def Spans (G : Graph V E) (b : StateOn E) (u : V) :=
  ∀ e, active b e = true →
    rep G (asConfig b) (G.src e) = rep G (asConfig b) u

def Anchored (G : Graph V E) (h : Mask E) (u v : V) :=
  ∀ e, h e = true → Path G h (G.src e) u ∨ Path G h (G.src e) v

theorem Spans.restrict (hs : Spans G b u) :
    inside G (asConfig b) (rep G (asConfig b) u) = b := by
  funext e
  by_cases he : b e = none
  · simp [inside,asConfig,he]
  · exact ite_eq_left (hs e (decide_eq_true he))

theorem marked_spans (hu : rep G a u = r) : Spans G (inside G a r) u := by
  intro e he
  exact propagate (rep G (asConfig (inside G a r)))
    (fun _ hh => edge_rep G _ (of_decide_eq_true hh))
    ((inside_active _ _ _ _).mp he).2 hu

theorem splice_spans (ha : Anchored G h u v) (hs : Separate f h) (hb : Spans G b u)
    (huv : rep G (asConfig (splice b f h q)) u = rep G (asConfig (splice b f h q)) v)
    (hl : ∀ x, rep G (asConfig b) x = rep G (asConfig b) u →
      rep G (asConfig (splice b f h q)) x = rep G (asConfig (splice b f h q)) u) :
    Spans G (splice b f h q) u := by
  intro e he
  by_cases hh : h e = true
  · have H : ∀ i, h i = true → (asConfig (V := V) (splice b f h q)) (.inr i) ≠ none :=
      fun i => on_paths hs i
    rcases ha e hh with hor|hor
    · exact hor.same H
    · exact (hor.same H).trans huv.symm
  · apply hl
    apply hb e
    by_contra hn
    have hz : b e = none := by simpa [active] using hn
    simp [active,splice,hh,hz] at he

variable [Fintype V]

def body (G : Graph V E) (b : StateOn E) (u : V) :=
  region G (asConfig b) (rep G (asConfig b) u)

theorem marked_body (hu : rep G a u = r) :
    body G (inside G a r) u = region G a r := by
  let c : Config V E := asConfig (inside G a r)
  ext x
  rw [body,mem_region,mem_region]
  constructor
  · intro h
    obtain ⟨_,w⟩ := (rep_eq G c x u).mp h
    have hw : ∀ y z k, G.Walk (untwisted E) (occupied c) y z k → rep G a y = rep G a z := by
      intro y z k p
      induction p with
      | nil => rfl
      | edge e he =>
        exact edge_rep G a (((inside_active _ _ _ _).mp (show active (inside G a r) e = true
          from he)).1)
      | rev _ ih => exact ih.symm
      | join _ _ ih ik => exact ih.trans ik
    exact (hw _ _ _ w).trans hu
  · intro h
    exact propagate (rep G c) (fun _ hh => edge_rep G _ (of_decide_eq_true hh)) h hu

variable [Fintype E] [DecidableEq V]

structure Output (G : Graph V E) (b c : StateOn E) (h : Mask E) (u v : V) : Prop where
  parity : Parity G (asConfig c) (signs {u} {v})
  connected : Spans G c u
  sub : body G b u ⊆ body G c u
  growth : Hull G (sites h) (body G b u) (body G c u)

theorem output_of_parity (ha : Anchored G h u v) (hs : Separate f h)
    (hb : Spans G b u) (hr : Routes G b f h u v)
    (hp : Parity G (asConfig (splice b f h q)) (signs {u} {v})) :
    Output G b (splice b f h q) h u v := by
  have hconn := repair_connect (G := G) (a := asConfig b) (r := rep G (asConfig b) u)
    (q := q) (u := u) (v := v) hs (by rw [hb.restrict]; exact hr) (by rw [hb.restrict]; exact hp)
  rw [hb.restrict] at hconn
  dsimp only at hconn
  have hl := fun x hx => hconn.2 x u hx rfl
  refine ⟨hp,splice_spans ha hs hb hconn.1 hl,?_,?_⟩
  · intro x hx
    exact (mem_region _).mpr (hl x ((mem_region _).mp hx))
  · have hw := splice_hull (G := G) (a := asConfig b) (u := u) (f := f) (h := h)
      (q := q) (r := rep G (asConfig b) u) rfl
    rw [hb.restrict] at hw
    exact hw

theorem physical_repair (he : FieldParity.Empty G a) (hv : Free G a r) (hu : rep G a u = r)
    (hf : flux G a f (mark G a r) ≠ 1) (hs : Separate f h)
    (hr : Routes G (inside G a r) f h u v) (ha : Anchored G h u v) :
    ∃ q, Below q h ∧ Output G (inside G a r) (splice (inside G a r) f h q) h u v := by
  rw [inside_flux] at hf
  obtain ⟨q,hq,hp⟩ := correction (inside_closed he hv) hs hf hr
  exact ⟨q,hq,output_of_parity ha hs (marked_spans hu) hr hp⟩

end Opening
#print axioms Opening.Spans.restrict
#print axioms Opening.marked_spans
#print axioms Opening.splice_spans
#print axioms Opening.marked_body
#print axioms Opening.output_of_parity
#print axioms Opening.physical_repair
