import OpeningBoundary

/-! Paths on the two faces can be overlapped arbitrarily. Spin tests
record the exact boundary of their sum modulo two. -/
noncomputable section
open IsingCover IsingCover.Graph FieldParity Finset
open scoped Classical
namespace Opening

variable {V E : Type*} {G : Graph V E} {f h p q : Mask E} {u v : V}

def Below (p h : Mask E) : Prop := ∀ e, p e = true → h e = true

def Path (G : Graph V E) (h : Mask E) (u v : V) :=
  ∃ k, G.Walk (untwisted E) h u v k

theorem Below.add (hp : Below p h) (hq : Below q h) : Below (plus p q) h := by
  intro e he
  cases he' : p e
  · exact hq e (by simpa [plus,he'] using he)
  · exact hp e he'

theorem Path.same {a : Config V E} (P : Path G h u v)
    (H : ∀ e, h e = true → a (.inr e) ≠ none) :
    rep G a u = rep G a v := by
  obtain ⟨_,w⟩ := P
  induction w with
  | nil => rfl
  | edge e he => exact edge_rep G a (H e he)
  | rev _ ih => exact ih.symm
  | join _ _ ih ij => exact ih.trans ij

variable [Fintype E]

theorem Path.parity (P : Path G h u v) : ∃ p, Below p h ∧
    ∀ x, chain G p x = ε (x u)*ε (x v) := by
  obtain ⟨_,w⟩ := P
  induction w with
  | nil =>
    exact ⟨fun _ => false,fun _ he => by contradiction,fun x => by rw [chain_false,square]⟩
  | edge e he =>
    refine ⟨fun i => decide (i = e),fun i hi => ?_,fun x => ?_⟩
    · rwa [of_decide_eq_true hi]
    · rw [chain,signal,prod_eq_single e]
      · simp [meet,jump,ε_xor]
      · intro i _ hi
        simp [meet,hi,ε]
      · simp
  | rev _ ih =>
    obtain ⟨p,hp,hc⟩ := ih
    exact ⟨p,hp,fun x => (hc x).trans (mul_comm _ _)⟩
  | @join a b c _ _ _ _ ih ij =>
    obtain ⟨p,hp,hc⟩ := ih
    obtain ⟨q,hq,hd⟩ := ij
    refine ⟨plus p q,hp.add hq,fun x => ?_⟩
    rw [chain_plus,hc,hd]
    calc
      _ = ε (x a)*ε (x c)*(ε (x b)*ε (x b)) := by ring
      _ = _ := by rw [square,mul_one]

theorem collect (G : Graph V E) (h : Mask E) (s : Finset E)
    (F : E → Spin V → ℝ)
    (H : ∀ i ∈ s, ∃ p, Below p h ∧ ∀ x, chain G p x = F i x) :
    ∃ p, Below p h ∧ ∀ x, chain G p x = ∏ i ∈ s, F i x := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => false,fun _ he => by contradiction,fun x => by rw [chain_false,prod_empty]⟩
  | @insert i s hi ih =>
    obtain ⟨p,hp,hc⟩ := H i (mem_insert_self _ _)
    obtain ⟨q,hq,hd⟩ := ih (fun j hj => H j (mem_insert_of_mem hj))
    exact ⟨plus p q,hp.add hq,fun x => by rw [chain_plus,hc,hd,prod_insert hi]⟩

theorem odd_test (hn : signal p ≠ 1) (d : Bool) :
    (∏ e, ε (p e && d)) = ε d := by
  cases d
  · simp [ε]
  · simp only [Bool.and_true]
    have hs := signal_sq p
    change signal p = -1
    rcases sq_eq_one_iff.mp (show signal p ^ 2 = 1 by rw [pow_two,hs]) with h|h
    · contradiction
    · exact h

theorem reroute (hn : signal p ≠ 1)
    (route : ∀ e, p e = true → Path G h (G.src e) u ∧ Path G h (G.dst e) v) :
    ∃ q, Below q h ∧ ∀ x, chain G q x = chain G p x * (ε (x u)*ε (x v)) := by
  let F : E → Spin V → ℝ := fun i x =>
    ε (p i && jump G x i) * ε (p i && xor (x u) (x v))
  have hi : ∀ i ∈ univ, ∃ q, Below q h ∧ ∀ x, chain G q x = F i x := by
    intro i _
    cases he : p i
    · exact ⟨fun _ => false,fun _ hh => by contradiction,fun x => by simp [F,he,chain_false,ε]⟩
    · obtain ⟨q,hq,hc⟩ := (route i he).1.parity
      obtain ⟨r,hr,hd⟩ := (route i he).2.parity
      refine ⟨plus q r,hq.add hr,fun x => ?_⟩
      simp only [chain_plus,hc,hd,F,he,Bool.true_and,jump,ε_xor]
      ring
  obtain ⟨r,hr,he⟩ := collect G h univ F hi
  refine ⟨r,hr,fun x => ?_⟩
  rw [he]
  simp only [F,prod_mul_distrib,odd_test hn,ε_xor]
  rfl

end Opening
#print axioms Opening.Below.add
#print axioms Opening.Path.same
#print axioms Opening.Path.parity
#print axioms Opening.collect
#print axioms Opening.odd_test
#print axioms Opening.reroute
