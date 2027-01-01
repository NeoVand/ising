import OpeningFine

/-! One chosen crossing in a slab. The partition of ports comes from
the actual occupied interior graph, with no assumption that the opened
state is connected. -/
noncomputable section
open IsingCover IsingCover.Graph FieldParity Finset
open scoped Classical
namespace Opening
variable {V E I : Type*} {G : Graph V E} {b : StateOn E}
    {f g h : Mask E} {S : Spin V}

def lower (G : Graph V E) (S : Spin V) : Mask E :=
  fun e => !(S (G.src e)) && S (G.dst e)

def upper (G : Graph V E) (S : Spin V) : Mask E :=
  fun e => S (G.src e) && !(S (G.dst e))

def restrict (G : Graph V E) (S : Spin V) (b : StateOn E) : StateOn E :=
  fun e => if S (G.src e) && S (G.dst e) then b e else none

def part (G : Graph V E) (S : Spin V) (b : StateOn E) : V → V :=
  rep G (asConfig (restrict G S b))

def portMask (p : Mask E) (label : E → I) (i : I) : Mask E :=
  fun e => p e && decide (label e = i)

theorem part_eq (e : E) (hi : b e = some true)
    (hs : S (G.src e) = true) (ht : S (G.dst e) = true) :
    part G S b (G.src e) = part G S b (G.dst e) := by
  apply edge_rep
  simp [asConfig,restrict,hs,ht,hi]

variable [Fintype E]

theorem signal_parts [Fintype I] (p : Mask E) (lab : E → I) :
    signal p = ∏ i, signal (portMask p lab i) := by
  rw [signal]
  simp only [signal]
  rw [prod_comm]
  apply prod_congr rfl
  intro e _
  rw [prod_eq_single (lab e)]
  · simp [portMask]
  · intro i _ hi
    simp [portMask,Ne.symm hi,ε]
  · simp

theorem component_balance (hc : Closed G b) (S : Spin V) (i : V) :
    signal (portMask (meet (odd b) (lower G S)) (part G S b ∘ G.dst) i) =
    signal (portMask (meet (odd b) (upper G S)) (part G S b ∘ G.src) i) := by
  let x := fun y => S y && decide (part G S b y = i)
  have he : meet (odd b) (jump G x) =
      plus (portMask (meet (odd b) (lower G S)) (part G S b ∘ G.dst) i)
        (portMask (meet (odd b) (upper G S)) (part G S b ∘ G.src) i) := by
    funext e
    by_cases hi : b e = some true
    · cases hs : S (G.src e) <;> cases ht : S (G.dst e) <;>
        simp [meet,jump,x,portMask,plus,lower,upper,odd,hi,hs,ht]
      rw [part_eq e hi hs ht]
    · simp [meet,odd,hi,plus,portMask]
  have hw := hc x
  rw [chain,he,signal_plus] at hw
  exact mul_right_cancel₀ (fun hz => by rw [hz,mul_zero] at hw; exact zero_ne_one hw)
    (hw.trans (signal_sq _).symm)

theorem port_witness {lab : E → I} {i : I}
    (hh : signal (portMask (meet (odd b) f) lab i) ≠ 1) :
    ∃ e, b e = some true ∧ f e = true ∧ lab e = i := by
  by_contra! hn
  apply hh
  apply prod_eq_one
  intro e _
  by_cases he : b e = some true
  · cases hf : f e
    · simp [portMask,meet,hf,ε]
    · simp [portMask,meet,hn e he hf,ε]
  · simp [portMask,meet,odd,he,ε]

variable [Fintype V]

theorem crossing_piece (hc : Closed G b) (ho : signal (meet (odd b) (lower G S)) ≠ 1) :
    ∃ i j, b i = some true ∧ lower G S i = true ∧ b j = some true ∧
      upper G S j = true ∧ part G S b (G.dst i) = part G S b (G.src j) ∧
      signal (portMask (meet (odd b) (lower G S)) (part G S b ∘ G.dst)
        (part G S b (G.dst i))) ≠ 1 ∧
      signal (portMask (meet (odd b) (upper G S)) (part G S b ∘ G.src)
        (part G S b (G.src j))) ≠ 1 := by
  rw [signal_parts _ (part G S b ∘ G.dst)] at ho
  obtain ⟨l,hl⟩ : ∃ l, signal (portMask (meet (odd b) (lower G S)) (part G S b ∘ G.dst) l) ≠ 1 := by
    by_contra! hh
    exact ho (prod_eq_one (fun i _ => hh i))
  have hr := hl
  rw [component_balance hc] at hr
  obtain ⟨i,h₁,h₂,hi⟩ := port_witness hl
  obtain ⟨j,h₃,h₄,hj⟩ := port_witness hr
  simp only [Function.comp_apply] at hi hj
  exact ⟨i,j,h₁,h₂,h₃,h₄,hi.trans hj.symm,hi.symm ▸ hl,hj.symm ▸ hr⟩

end Opening
#print axioms Opening.part_eq
#print axioms Opening.signal_parts
#print axioms Opening.component_balance
#print axioms Opening.port_witness
#print axioms Opening.crossing_piece
