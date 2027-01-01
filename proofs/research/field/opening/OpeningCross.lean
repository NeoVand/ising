import OpeningPorts

/-! A proper interval of levels has an odd piece joining its two
extreme layers. It supplies a genuine nearest-neighbor crossing path,
independently of the estimates on its diameter or transverse drift. -/
noncomputable section
open IsingCover IsingCover.Graph FieldParity Finset
open scoped Classical
namespace Opening

variable {V E : Type*} {G : Graph V E} {b : StateOn E} {f : Mask E}
    {z : V → ℤ} {l r n : ℤ} {S : Spin V} {x y u : V}

def strip (z : V → ℤ) (l r : ℤ) : Spin V := fun v => decide (l ≤ z v ∧ z v ≤ r)

structure Proper (l r n : ℤ) : Prop where
  low : 0 ≤ l
  order : l ≤ r
  high : r < n
  short : r-l+1 < n

def previous (l n : ℤ) := if l=0 then n-1 else l-1

theorem Proper.ports (h : Proper l r n) (hz : Levels G z n f) (e : E) :
    (lower G (strip z l r) e = true → z (G.dst e) = l) ∧
    (upper G (strip z l r) e = true → z (G.src e) = r) ∧
    (strip z l r (G.src e) = true → strip z l r (G.dst e) = true → f e = false) := by
  obtain ⟨hl,ho,hr,hh⟩ := h
  have hu := hz.1 (G.src e)
  have hv := hz.1 (G.dst e)
  have he := hz.2 e
  cases hf : f e <;> simp [hf,lower,upper,strip,bit] at he ⊢ <;> omega

theorem Proper.seam (h : Proper l r n) (hz : Levels G z n f) :
    lower G (strip z l r) = recut G z (previous l n) f := by
  funext e
  obtain ⟨hl,ho,hr,hh⟩ := h
  have hu := hz.1 (G.src e)
  have hv := hz.1 (G.dst e)
  have he := hz.2 e
  have hg (a d : Bool) : xor a d = true ↔ a ≠ d := by cases a <;> cases d <;> simp
  have hc (a d : Bool) : a ≠ d ↔ ¬ (a = true ↔ d = true) := by
    cases a <;> cases d <;> simp
  apply Bool.eq_iff_iff.mpr
  cases hf : f e <;> by_cases hl' : l=0 <;>
    simp [lower,strip,recut,jump,lowSide,hf,bit,previous,hl',hg,hc] at he ⊢ <;> omega

theorem part_subset [Fintype V] (hs : Spans G b u) (hx : x ∈ body G b u)
    (hS : S x = true) (hy : part G S b y = part G S b x) :
    y ∈ body G b u ∧ S y = true := by
  have hr : ∀ i, active (inside G (asConfig (restrict G S b)) (part G S b x)) i = true →
      (rep G (asConfig b) (G.src i),S (G.src i)) =
      (rep G (asConfig b) (G.dst i),S (G.dst i)) := by
    intro i hi
    have he : restrict G S b i ≠ none := ((inside_active _ _ _ _).mp hi).1
    by_cases h : S (G.src i) = true ∧ S (G.dst i) = true
    · have hb : active b i = true := by simpa [active,restrict,h.1,h.2] using he
      exact Prod.ext ((hs i hb).trans
        ((mem_region _).mp (hs.endpoints _ hb).2).symm) (h.1.trans h.2.symm)
    · simp [restrict,h] at he
  have he := propagate (fun i => (rep G (asConfig b) i,S i)) hr hy rfl
  exact ⟨(mem_region _).mpr ((congrArg Prod.fst he).trans ((mem_region _).mp hx)),
    (congrArg Prod.snd he).trans hS⟩

variable [Fintype E] [Fintype V]

theorem Proper.cross (h : Proper l r n) (hz : Levels G z n f)
    (hc : Closed G b) (ho : signal (meet (odd b) f) ≠ 1) (hs : Spans G b u) :
    ∃ x y A m, x ∈ A ∧ y ∈ A ∧ z x = l ∧ z y = r ∧ A ⊆ body G b u ∧
      (∀ v ∈ A, l ≤ z v ∧ z v ≤ r) ∧ Path G m x y ∧
      ∀ e, m e = true → f e = false ∧ G.src e ∈ A ∧ G.dst e ∈ A := by
  let S := strip z l r
  have hn : 0 ≤ previous l n ∧ previous l n < n := by
    have := h.low
    have := h.high
    have := h.order
    unfold previous
    split <;> omega
  have he : signal (meet (odd b) (lower G S)) ≠ 1 := by
    unfold S
    rw [h.seam hz]
    exact ((hz.recut hn.1 hn.2).1.signal hc).trans_ne ho
  obtain ⟨i,j,hi,hl,_,hr,hij,_⟩ := crossing_piece hc he
  let a : Config V E := asConfig (restrict G S b)
  let x := G.dst i
  let y := G.src j
  let c := inside G a (rep G a x)
  let A := region G a (rep G a x)
  have hx : x ∈ A := (mem_region _).mpr rfl
  have hy : y ∈ A := (mem_region _).mpr hij.symm
  have hu : x ∈ body G b u := (hs.endpoints i (by simp [active,hi])).2
  have hS : S x = true := (Bool.and_eq_true_iff.mp hl).2
  have hd (d) (hh : d ∈ A) := part_subset hs hu hS ((mem_region _).mp hh)
  refine ⟨x,y,A,active c,hx,hy,(h.ports hz i).1 hl,(h.ports hz j).2.1 hr,
    fun d hh => (hd d hh).1,fun d hh => of_decide_eq_true (hd d hh).2,?_,?_⟩
  · have hb : y ∈ body G c x := by
      rw [show body G c x = A from marked_body (G := G) (a := a) (u := x) rfl]
      exact hy
    exact (rep_eq G (asConfig c) x y).mp ((mem_region _).mp hb).symm
  · intro e hh
    obtain ⟨hp,hq⟩ := (inside_active G a (rep G a x) e).mp hh
    have hs : G.src e ∈ A := (mem_region _).mpr hq
    have ht : G.dst e ∈ A := (mem_region _).mpr ((edge_rep G a hp).symm.trans hq)
    exact ⟨(h.ports hz e).2.2 (hd _ hs).2 (hd _ ht).2,hs,ht⟩

end Opening
#print axioms Opening.Proper.ports
#print axioms Opening.Proper.seam
#print axioms Opening.part_subset
#print axioms Opening.Proper.cross
