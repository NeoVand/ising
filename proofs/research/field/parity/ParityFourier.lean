import ParityEdge
noncomputable section
namespace FieldParity
open IsingCover IsingCover.Graph
variable {V E : Type*}
def translate (t : Spin V) : Spin V ≃ Spin V where
  toFun x := plus t x
  invFun x := plus t x
  left_inv x := by ext v; simp [plus]
  right_inv x := by ext v; simp [plus]

def Char (f : Spin V → ℝ) := ∀ t x, f (plus t x) = f t * f x

theorem Char.mul {f g : Spin V → ℝ} (hf : Char f) (hg : Char g) :
    Char (fun x => f x * g x) := by
  intro x y
  dsimp
  rw [hf x y,hg x y]
  ring

theorem Char.trivial : Char (fun _ : Spin V => (1:ℝ)) := by intro x y; simp

theorem kill [Fintype V] [DecidableEq V] (w f : Spin V → ℝ)
    (hf : Char f) {t : Spin V} (ht : f t ≠ 1) (hw : ∀ x, w (plus t x) = w x) :
    ∑ x, w x * f x = 0 := by
  have he : ∑ x, w x * f x = f t * ∑ x, w x * f x := by
    rw [Finset.mul_sum]
    symm
    apply Fintype.sum_equiv (translate t)
    intro x
    change _ = w (plus t x) * f (plus t x)
    rw [hw,hf]
    ring
  exact (mul_eq_zero.mp (show (f t - 1) * ∑ x, w x * f x = 0 by
    rw [sub_mul,one_mul,sub_eq_zero]; exact he.symm)).resolve_left (sub_ne_zero.mpr ht)

variable (G : Graph V E)
theorem left_plus (t u : Spin V) (i : Bonds V E) :
    left G (plus t u) i = xor (left G t i) (left G u i) := by
  cases i <;> rfl

theorem right_plus (t u : Spin V) (i : Bonds V E) :
    right G (plus t u) i = xor (right G t i) (right G u i) := by
  cases i <;> rfl

def Valid (a : Config V E) (t : Spin V) :=
  ∀ i, a i ≠ none → left G t i = right G t i
variable [Fintype V] [Fintype E] (a : Config V E)

theorem valid_gate {t : Spin V} (ht : Valid G a t) : gate G a t = 1 := by
  apply Finset.prod_eq_one
  intro i _
  by_cases h : a i = none
  · simp [allow,h]
  · simp [allow,ht i h]

theorem gate_zero {t : Spin V} (ht : ¬ Valid G a t) : gate G a t = 0 := by
  unfold Valid at ht
  push Not at ht
  obtain ⟨i,hi,h⟩ := ht
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [allow,hi,h]

theorem gate_move {t : Spin V} (ht : Valid G a t) (x : Spin V) :
    gate G a (plus t x) = gate G a x := by
  apply Finset.prod_congr rfl
  intro i _
  by_cases he : a i = none
  · simp [allow,he]
  rw [left_plus,right_plus,ht i he]
  cases h : right G t i <;> cases h1 : left G x i <;> cases h2 : right G x i <;> rfl

theorem boundary_char : Char (boundary G a) := by
  intro t x
  unfold boundary
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [left_plus,right_plus,← phase_xor]
  congr 1
  cases left G t i <;> cases left G x i <;> cases right G t i <;> cases right G x i <;> rfl

theorem flux_char (f : Mask E) : Char (flux G a f) := by
  intro t x
  unfold flux
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [left_plus,← phase_xor]
  cases ht : twist f i <;> simp

theorem base_flux (t : Spin V) : flux G a (untwisted E) t = 1 := by
  apply Finset.prod_eq_one
  intro i _
  cases i <;> simp [phase,twist,untwisted,ε]

end FieldParity
#print axioms FieldParity.kill
#print axioms FieldParity.valid_gate
#print axioms FieldParity.gate_zero
#print axioms FieldParity.gate_move
#print axioms FieldParity.boundary_char
#print axioms FieldParity.flux_char
#print axioms FieldParity.base_flux
