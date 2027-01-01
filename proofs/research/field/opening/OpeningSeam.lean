import OpeningMarked

/-! Moving the seam by a change of representatives. A level is indexed
by a genuine integer between zero and n−1. All oriented bonds are
horizontal or point up one unit in the covering space. -/
noncomputable section
open IsingCover IsingCover.Graph FieldParity Finset
open scoped Classical
namespace Opening
variable {V E : Type*} {G : Graph V E} {b : StateOn E} {f g : Mask E}
  {z : V → ℤ} {s n : ℤ} {p : Spin V}

def bit (d : Bool) : ℤ := if d then 1 else 0

def Change (G : Graph V E) (f g : Mask E) (p : Spin V) :=
  ∀ e, bit (g e) + bit (p (G.dst e)) = bit (f e) + bit (p (G.src e))

def Levels (G : Graph V E) (z : V → ℤ) (n : ℤ) (f : Mask E) :=
  (∀ v, 0 ≤ z v ∧ z v < n) ∧ ∀ e, z (G.dst e) + n*bit (f e) = z (G.src e) ∨
    z (G.dst e) + n*bit (f e) = z (G.src e) + 1

def lowSide (z : V → ℤ) (s : ℤ) : Spin V := fun v => decide (z v ≤ s)

def recut (G : Graph V E) (z : V → ℤ) (s : ℤ) (f : Mask E) : Mask E :=
  fun e => xor (f e) (jump G (lowSide z s) e)

theorem Levels.recut (hz : Levels G z n f) (hs : 0 ≤ s) (hn : s < n) :
    Change G f (Opening.recut G z s f) (lowSide z s) ∧
      ∀ e, Opening.recut G z s f e = true → z (G.src e) = s := by
  have hh (e) :
      bit (Opening.recut G z s f e) + bit (lowSide z s (G.dst e)) =
        bit (f e) + bit (lowSide z s (G.src e)) ∧
      (Opening.recut G z s f e = true → z (G.src e) = s) := by
    have hu := hz.1 (G.src e)
    have hv := hz.1 (G.dst e)
    have he := hz.2 e
    cases hf : f e <;> by_cases ha : z (G.src e) ≤ s <;> by_cases hb : z (G.dst e) ≤ s <;>
      simp [Opening.recut,jump,lowSide,bit,hf,ha,hb] at he ⊢ <;> omega
  exact ⟨fun e => (hh e).1, fun e => (hh e).2⟩

theorem Change.mask (hc : Change G f g p) :
    meet (odd b) g = plus (meet (odd b) f) (meet (odd b) (jump G p)) := by
  funext e
  have he := hc e
  simp only [meet,plus,jump]
  revert he
  cases g e <;> cases f e <;> cases p (G.src e) <;> cases p (G.dst e) <;>
    cases odd b e <;> norm_num [bit]

variable [Fintype E]

theorem Change.signal (hc : Change G f g p) (hb : Closed G b) :
    Opening.signal (meet (odd b) g) = Opening.signal (meet (odd b) f) := by
  rw [hc.mask,signal_plus,show Opening.signal (meet (odd b) (jump G p)) = 1 from hb p,
    mul_one]

theorem crosses (hn : signal (meet (odd b) f) ≠ 1) :
    ∃ e, active b e = true ∧ f e = true := by
  by_contra! h
  apply hn
  apply prod_eq_one
  intro i _
  by_cases hi : b i = some true
  · have hh := h i (by simp [active,hi])
    simp [meet,hh,ε]
  · simp [meet,odd,hi,ε]

end Opening
#print axioms Opening.Levels.recut
#print axioms Opening.Change.mask
#print axioms Opening.Change.signal
#print axioms Opening.crosses
