import ParityRing

/-! Internal currents on a free connected set. The values of an edge
are absent, positive even, or odd. The character and coefficients are
those of FieldParity's finite two-spin expansion. -/
noncomputable section
namespace FieldGlue
open Finset IsingCover FieldParity
open scoped Classical

structure Net (V E : Type) where
  src : E → V
  dst : E → V
  K : E → ℝ

abbrev Charge (E : Type) := E → State

variable {V E : Type} {a : Charge E}

def gradient (G : Net V E) (x : V → Bool) : E → Bool :=
  fun e => xor (x (G.src e)) (x (G.dst e))

def stays (G : Net V E) (a : Charge E) (x : V → Bool) :=
  ∀ e, a e ≠ none → x (G.src e) = x (G.dst e)

/-- The cut characterization of connectivity. -/
def connects (G : Net V E) (a : Charge E) :=
  ∀ x : V → Bool, stays G a x → ∀ u v, x u = x v

variable [Fintype E]
def sign (a : Charge E) (f : E → Bool) := ∏ e, phase (a e) (f e)
def edgeWt (G : Net V E) (a : Charge E) := ∏ e, c (G.K e) (a e)
def bd (G : Net V E) (a : Charge E) (x : V → Bool) := sign a (gradient G x)

def sourceless (G : Net V E) (a : Charge E) :=
  ∀ x, bd G a x = 1

def pair (G : Net V E) (a : Charge E) (u v : V) :=
  ∀ x, bd G a x = ε (xor (x u) (x v))

def openState (G : Net V E) (a : Charge E) (u v : V) :=
  pair G a u v ∧ connects G a

def ringState (G : Net V E) (a : Charge E) (f : E → Bool) :=
  sourceless G a ∧ sign a f ≠ 1 ∧ connects G a

variable [Fintype V]

def openMass (G : Net V E) (u v : V) :=
  ∑ a : Charge E, if openState G a u v then internal (Fintype.card V) (edgeWt G a) else 0

def oddMass (G : Net V E) (f : E → Bool) :=
  ∑ a : Charge E, if ringState G a f then internal (Fintype.card V) (edgeWt G a) else 0

omit [Fintype V] in
theorem sign_xor (a : Charge E) (f g : E → Bool) :
    sign a (fun e => xor (f e) (g e)) = sign a f * sign a g := by
  simp only [sign,phase_xor,prod_mul_distrib]

theorem sign_zero (a : Charge E) : sign a (fun _ => false) = 1 := by
  simp [sign,phase,ε]

theorem sign_sq (a : Charge E) (f : E → Bool) : sign a f * sign a f = 1 := by
  rw [← sign_xor]
  simp only [Bool.xor_self,sign_zero]

theorem sign_odd (a : Charge E) (f : E → Bool) (ho : sign a f ≠ 1) :
    sign a f = -1 := by
  have h := sign_sq a f
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (sign a f - (-1))*(sign a f-1) = 0 by
    linarith)).resolve_right (sub_ne_zero.mpr ho))

variable {G : Net V E}

omit [Fintype V] in
theorem gauge (h : sourceless G a) (f : E → Bool) (x : V → Bool) :
    sign a (fun e => xor (f e) (gradient G x e)) = sign a f := by
  rw [sign_xor,show sign a (gradient G x) = 1 from h x,mul_one]

omit [Fintype V] in
theorem bd_plus (G : Net V E) (a : Charge E) (x y : V → Bool) :
    bd G a (plus x y) = bd G a x * bd G a y := by
  unfold bd
  rw [← sign_xor]
  congr 1
  funext e
  simp only [gradient,plus]
  cases x (G.src e) <;> cases y (G.src e) <;> cases x (G.dst e) <;> cases y (G.dst e) <;> rfl

omit [Fintype V] in
theorem bd_constant (G : Net V E) (a : Charge E) (b : Bool) :
    bd G a (fun _ => b) = 1 := by
  unfold bd gradient
  simp only [Bool.xor_self,sign_zero]

omit [Fintype V] in
theorem stays.bd_one {x : V → Bool} (h : stays G a x) : bd G a x = 1 := by
  apply prod_eq_one
  intro e _
  by_cases he : a e = none
  · simp [phase,he]
  · simp [gradient,h e he,phase,ε]

omit [Fintype V] in
theorem pair.ends {x : V → Bool} {u v : V} (hp : pair G a u v) (h : stays G a x) :
    x u = x v := by
  have hh := hp x
  rw [h.bd_one] at hh
  cases hx : x u <;> cases hy : x v <;> first | rfl | norm_num [hx,hy,ε] at hh

theorem openMass_nonneg (G : Net V E) (hK : ∀ e, 0 ≤ G.K e) (u v : V) :
    0 ≤ openMass G u v := by
  apply sum_nonneg
  intro a _
  split
  · exact div_nonneg (mul_nonneg (prod_nonneg fun e _ => c_nonneg (hK e) _) (by norm_num))
      (by positivity)
  · exact le_rfl

end FieldGlue
#print axioms FieldGlue.sign_xor
#print axioms FieldGlue.sign_zero
#print axioms FieldGlue.sign_sq
#print axioms FieldGlue.sign_odd
#print axioms FieldGlue.gauge
#print axioms FieldGlue.bd_plus
#print axioms FieldGlue.bd_constant
#print axioms FieldGlue.stays.bd_one
#print axioms FieldGlue.pair.ends
#print axioms FieldGlue.openMass_nonneg

