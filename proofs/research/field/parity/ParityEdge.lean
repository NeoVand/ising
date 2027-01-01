import Cover

/-!
Finite Fourier expansion for a two-sheet Ising cover. A bit of value
false represents a positive sign. The ghost spin is fixed positive.
-/
noncomputable section
namespace FieldParity
open IsingCover IsingCover.Graph Real

abbrev State := Option Bool
abbrev Bonds (V E : Type*) := V ⊕ E
abbrev Config (V E : Type*) := Bonds V E → State

def ε (b : Bool) : ℝ := if b then -1 else 1

theorem ε_xor (b c : Bool) : ε (xor b c) = ε b * ε c := by
  cases b <;> cases c <;> simp [ε]

def c (J : ℝ) : State → ℝ
  | none => 1
  | some false => cosh (2*J)-1
  | some true => sinh (2*J)

theorem c_nonneg {J : ℝ} (hj : 0 ≤ J) (k : State) : 0 ≤ c J k := by
  rcases k with _|(_|_)
  · simp [c]
  · have hp := exp_pos (2*J)
    have he : exp (2*J) * exp (-(2*J)) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
    rw [c,cosh_eq]
    apply nonneg_of_mul_nonneg_left _ hp
    nlinarith [sq_nonneg (exp (2*J)-1)]
  · rw [c,sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith))) (by norm_num)

def allow (k : State) (b : Bool) : ℝ :=
  if k = none ∨ b = false then 1 else 0

def phase (k : State) (b : Bool) : ℝ := if k = some true then ε b else 1

theorem phase_xor (k : State) (b d : Bool) :
    phase k (xor b d) = phase k b * phase k d := by
  unfold phase
  split_ifs <;> simp [ε_xor]

def entry (J : ℝ) (f x y t u : Bool) (k : State) :=
  c J k * allow k (xor t u) * phase k (xor x y) * phase k (f && t)

set_option maxHeartbeats 1000000 in
theorem edge_sum (J : ℝ) (f x y t u : Bool) :
    (∑ k, entry J f x y t u k) =
      edge J f (!x) (!(xor x t)) (!y) (!(xor y u)) := by
  rw [Fintype.sum_option,Fintype.sum_bool]
  cases f <;> cases x <;> cases y <;> cases t <;> cases u <;>
    simp [entry, c, allow, phase, ε, edge, interaction, spin, first, cosh_eq, sinh_eq,
      ← exp_add, two_mul] <;> ring

variable {V E : Type*}
def plus (a b : Spin V) : Spin V := fun v => xor (a v) (b v)

def rotate : Pair V ≃ Pair V where
  toFun z := (fun v => !(z.1 v), fun v => !(xor (z.1 v) (z.2 v)))
  invFun z := (fun v => !(z.1 v), plus z.1 z.2)
  left_inv z := by
    ext v <;> cases h : z.1 v <;> cases k : z.2 v <;> simp [plus,h,k]
  right_inv z := by
    ext v <;> cases h : z.1 v <;> cases k : z.2 v <;> simp [plus,h,k]
variable (G : Graph V E)
def left (a : Spin V) : Bonds V E → Bool :=
  Sum.elim a (fun e => a (G.src e))

def right (a : Spin V) : Bonds V E → Bool :=
  Sum.elim (fun _ => false) (fun e => a (G.dst e))

def twist (f : Mask E) : Bonds V E → Bool := Sum.elim (fun _ => false) f
def J : Bonds V E → ℝ := Sum.elim G.h G.K

def term (f : Mask E) (x t : Spin V) (i : Bonds V E) :=
  entry (J G i) (twist f i) (left G x i) (right G x i) (left G t i) (right G t i)

variable [Fintype V] [Fintype E]
def coeff (a : Config V E) := ∏ i, c (J G i) (a i)
def gate (a : Config V E) (t : Spin V) :=
  ∏ i, allow (a i) (xor (left G t i) (right G t i))
def boundary (a : Config V E) (x : Spin V) :=
  ∏ i, phase (a i) (xor (left G x i) (right G x i))
def flux (a : Config V E) (f : Mask E) (t : Spin V) :=
  ∏ i, phase (a i) (twist f i && left G t i)

theorem expand [DecidableEq V] [DecidableEq E] (f : Mask E) (x t : Spin V) :
    G.coverWeight f (rotate (x,t)) =
    ∑ a, coeff G a * gate G a t * boundary G a x * flux G a f t := by
  have h : G.coverWeight f (rotate (x,t)) = ∏ i, ∑ k, term G f x t i k := by
    rw [Fintype.prod_sum_type]
    simp only [term, edge_sum, coverWeight, pairFields, rotate, Equiv.coe_fn_mk, left, right,
      J, twist, Sum.elim_inl, Sum.elim_inr]
    congr 1
    apply Finset.prod_congr rfl
    intro v _
    simp [edge,interaction,first,field,spin]
  rw [h,Fintype.prod_sum (κ:=fun _ => State)]
  simp only [term,entry,Finset.prod_mul_distrib,coeff,gate,boundary,flux]
end FieldParity
#print axioms FieldParity.c_nonneg
#print axioms FieldParity.edge_sum
#print axioms FieldParity.expand
