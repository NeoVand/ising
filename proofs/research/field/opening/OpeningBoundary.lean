import ParityRing

/-! Work with the very same edge states and spin tests as the
two-replica cover. A component is isolated by its root, not by assigning
extra colors to its ports. -/
noncomputable section
open IsingCover IsingCover.Graph FieldParity Finset
open scoped Classical
namespace Opening

variable {V E : Type*} (G : Graph V E)

abbrev StateOn (E : Type*) := E → State

def asConfig (b : StateOn E) : Config V E := Sum.elim (fun _ => none) b

def odd (b : StateOn E) : Mask E := fun e => decide (b e = some true)

def inside (a : Config V E) (r : V) (e : E) :=
  if rep G a (G.src e) = r then a (.inr e) else none

def active (b : StateOn E) : Mask E := fun e => decide (b e ≠ none)

def jump (x : Spin V) (e : E) := xor (x (G.src e)) (x (G.dst e))

def meet (p q : Mask E) := fun e => p e && q e

def signal [Fintype E] (p : Mask E) := ∏ e, ε (p e)

def chain [Fintype E] (p : Mask E) (x : Spin V) := signal (meet p (jump G x))

theorem phase_eq (k : State) (d : Bool) :
    phase k d = ε (decide (k = some true) && d) := by
  rcases k with _|(_|_) <;> simp [phase, ε]

theorem square (d : Bool) : ε d * ε d = 1 := by cases d <;> simp [ε]

variable [Fintype E]

theorem signal_plus (p q : Mask E) : signal (plus p q) = signal p * signal q := by
  simp only [signal,plus,ε_xor,prod_mul_distrib]

theorem chain_plus (p q : Mask E) (x : Spin V) :
    chain G (plus p q) x = chain G p x * chain G q x := by
  have he : meet (plus p q) (jump G x) = plus (meet p (jump G x)) (meet q (jump G x)) := by
    funext e
    simp only [meet,plus]
    cases jump G x e <;> simp
  rw [chain,he,signal_plus]
  rfl

theorem signal_sq (p : Mask E) : signal p * signal p = 1 := by
  rw [signal,← prod_mul_distrib]
  exact prod_eq_one (fun e _ => square _)

theorem signal_false : signal (fun _ : E => false) = 1 := by simp [signal,ε]

theorem chain_false (x : Spin V) : chain G (fun _ => false) x = 1 := by
  simp [chain,signal,meet,ε]

variable [Fintype V]

theorem as_boundary (b : StateOn E) (x : Spin V) :
    boundary G (asConfig b) x = chain G (odd b) x := by
  rw [boundary,Fintype.prod_sum_type]
  simp [asConfig,phase_eq,left,right,chain,signal,meet,jump,odd,ε]

omit [Fintype E] [Fintype V] in
theorem inside_active (a : Config V E) (r : V) (e : E) :
    active (inside G a r) e = true ↔ a (.inr e) ≠ none ∧ rep G a (G.src e) = r := by
  by_cases h : rep G a (G.src e) = r <;> simp [active,inside,h]

variable [DecidableEq V]

theorem inside_chain (a : Config V E) (r : V) (h : Free G a r)
    (x : Spin V) : chain G (odd (inside G a r)) x =
    boundary G a (fun v => mark G a r v && x v) := by
  rw [boundary,Fintype.prod_sum_type]
  have hg : (∏ v, phase (a (.inl v)) (xor (mark G a r v && x v) false)) = 1 := by
    apply prod_eq_one
    intro v _
    by_cases hv : rep G a v = r
    · simp [h v hv,phase]
    · simp [mark,hv,phase,ε]
  rw [show (∏ v, phase (a (.inl v)) (xor (left G (fun v => mark G a r v && x v) (.inl v))
      (right G (fun v => mark G a r v && x v) (.inl v)))) = 1 from hg, one_mul]
  apply prod_congr rfl
  intro e _
  by_cases ha : a (.inr e) = none
  · simp [odd,inside,meet,phase,ha,ε]
  have he := edge_rep G a ha
  by_cases hr : rep G a (G.dst e) = r <;>
    simp [inside,odd,meet,jump,left,right,phase_eq,mark,he,hr,ε]

theorem inside_flux (a : Config V E) (r : V) (f : Mask E) :
    flux G a f (mark G a r) = signal (meet (odd (inside G a r)) f) := by
  rw [flux,Fintype.prod_sum_type]
  simp only [twist, Sum.elim_inl,Bool.false_and,phase_eq,Bool.and_false,
    show ε false = 1 from rfl,prod_const_one,one_mul]
  apply prod_congr rfl
  intro e _
  by_cases hr : rep G a (G.src e) = r <;>
    simp [left,inside,odd,meet,mark,hr]

end Opening
#print axioms Opening.phase_eq
#print axioms Opening.square
#print axioms Opening.signal_plus
#print axioms Opening.chain_plus
#print axioms Opening.signal_sq
#print axioms Opening.signal_false
#print axioms Opening.chain_false
#print axioms Opening.inside_active
#print axioms Opening.as_boundary
#print axioms Opening.inside_chain
#print axioms Opening.inside_flux
