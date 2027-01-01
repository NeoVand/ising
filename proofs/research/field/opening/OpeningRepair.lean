import OpeningPaths

/-! Source repair on arbitrary prescribed face paths. All bonds of these
paths become occupied. No choices of spanning tree, pairings or crossing
piece are required. -/
noncomputable section
open IsingCover IsingCover.Graph FieldParity Finset
open scoped Classical
namespace Opening

variable {V E X : Type*} {G : Graph V E} {f h q : Mask E} {u v r : V}
  {b : StateOn E} {a : Config V E}

def Separate (f h : Mask E) := ∀ e, f e = true → h e = false

def Routes (G : Graph V E) (b : StateOn E) (f h : Mask E) (u v : V) :=
  ∀ e, active b e = true → f e = true →
    Path G h (G.src e) u ∧ Path G h (G.dst e) v

def splice (b : StateOn E) (f h q : Mask E) : StateOn E :=
  fun e => if f e then none else if h e then some (xor (odd b e) (q e)) else b e

theorem splice_odd (hf : Separate f h) (hq : Below q h) (b : StateOn E) :
    odd (splice b f h q) = plus (odd b) (plus (meet (odd b) f) q) := by
  funext e
  by_cases he : q e = true
  · have hh := hq e he
    have hn : f e ≠ true := fun hp => by rw [hf e hp] at hh; contradiction
    simp [odd,splice,plus,meet,hh,he,hn]
  · have ha := hf e
    rcases hb : b e with _|(_|_) <;> cases hs : f e <;> cases ht : h e <;>
      simp_all [odd,splice,plus,meet]

theorem on_paths (hf : Separate f h) (e : E) (he : h e = true) :
    splice b f h q e ≠ none := by
  have hn : f e ≠ true := fun hp => by rw [hf e hp] at he; contradiction
  simp [splice,hn,he]

theorem retain (e : E) (ha : active b e = true) (he : f e ≠ true) :
    splice b f h q e ≠ none := by
  cases ht : h e <;> simp_all [splice,active]

theorem propagate (F : V → X)
    (he : ∀ e, active (inside G a r) e = true → F (G.src e) = F (G.dst e))
    (hu : rep G a u = r) (hv : rep G a v = r) : F u = F v := by
  obtain ⟨_,w⟩ := (rep_eq G a u v).mp (hu.trans hv.symm)
  clear hv
  induction w with
  | nil => rfl
  | edge i hi =>
    exact he i ((inside_active _ _ _ _).mpr ⟨by simpa [occupied] using hi,hu⟩)
  | rev w ih => exact (ih (w.same_root.trans hu)).symm
  | join w _ ih ik => exact (ih hu).trans (ik (w.same_root.symm.trans hu))

variable [Fintype E]

def Closed (G : Graph V E) (b : StateOn E) : Prop := ∀ x, chain G (odd b) x = 1

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem correction (hc : Closed G b) (hs : Separate f h)
    (hn : signal (meet (odd b) f) ≠ 1) (hr : Routes G b f h u v) :
    ∃ q, Below q h ∧ Parity G (asConfig (splice b f h q)) (signs {u} {v}) := by
  obtain ⟨q,hq,he⟩ := reroute (G := G) (h := h) (u := u) (v := v) hn (by
    intro e hp
    have ht := Bool.and_eq_true_iff.mp hp
    apply hr e _ ht.2
    have hb : b e = some true := of_decide_eq_true ht.1
    simp [active,hb])
  refine ⟨q,hq,fun x => ?_⟩
  rw [as_boundary,splice_odd hs hq,chain_plus,chain_plus,he,hc x,one_mul,← mul_assoc,
    show chain G (meet (odd b) f) x * chain G (meet (odd b) f) x = 1 from signal_sq _,
    one_mul]
  simp only [signs,source,prod_singleton,mul_mul_mul_comm (ε (x u)) (ε (x v)) (ε (x u)),
    square,one_mul]

theorem inside_closed (hc : FieldParity.Empty G a) (hv : Free G a r) :
    Closed G (inside G a r) := by
  intro x
  rw [inside_chain G a r hv]
  exact hc _

theorem repair_connect (hs : Separate f h) (hr : Routes G (inside G a r) f h u v)
    (hp : Parity G (asConfig (splice (inside G a r) f h q)) (signs {u} {v})) :
    let c : Config V E := asConfig (splice (inside G a r) f h q)
    rep G c u = rep G c v ∧
    ∀ x y, rep G a x = r → rep G a y = r → rep G c x = rep G c y := by
  let c : Config V E := asConfig (splice (inside G a r) f h q)
  have huv : rep G c u = rep G c v := pair_connected G c u v hp (fun _ _ => rfl)
  have H : ∀ e, h e = true → c (.inr e) ≠ none := fun e => on_paths hs e
  refine ⟨huv,fun _ _ => propagate (rep G c) ?_⟩
  intro e ha
  by_cases he : f e = true
  · obtain ⟨lo,hi⟩ := hr e ha he
    exact (lo.same H).trans (huv.trans (hi.same H).symm)
  · exact edge_rep G c (retain e ha he)

end Opening
#print axioms Opening.splice_odd
#print axioms Opening.on_paths
#print axioms Opening.retain
#print axioms Opening.propagate
#print axioms Opening.correction
#print axioms Opening.inside_closed
#print axioms Opening.repair_connect
