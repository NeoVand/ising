import ParitySum
noncomputable section
namespace FieldParity
open IsingCover IsingCover.Graph
open scoped Classical
variable {V E : Type*}

def monomial (A : Finset V) (s : Spin V) := ∏ i ∈ A, spin (s i)
def source (A : Finset V) (x : Spin V) := ∏ i ∈ A, ε (x i)

theorem source_char (A : Finset V) : Char (source A) := by
  intro x y
  simp only [source,plus,ε_xor,Finset.prod_mul_distrib]

theorem sign_spin (b : Bool) : spin (!b) = ε b := by cases b <;> rfl

theorem mono₁ (A : Finset V) (x t : Spin V) :
    monomial A (rotate (x,t)).1 = source A x := by
  apply Finset.prod_congr rfl
  intro i _
  exact sign_spin (x i)

theorem mono₂ (B : Finset V) (x t : Spin V) :
    monomial B (rotate (x,t)).2 = source B x * source B t := by
  rw [← source_char B x t]
  apply Finset.prod_congr rfl
  intro i _
  exact sign_spin (xor (x i) (t i))

variable (G : Graph V E) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def signs (A B : Finset V) (x : Spin V) := source A x * source B x

omit [DecidableEq E] in
theorem base_transform (f : Mask E) :
    transform G f (fun _ => 1) (fun _ => 1) = G.coverZ f := by
  unfold transform coverZ
  rw [← Equiv.sum_comp rotate (fun s => G.coverWeight f s),Fintype.sum_prod_type]
  simp

def Empty (a : Config V E) := ∀ x, boundary G a x = 1

/-- Some union of occupied components avoiding the ghost carries odd
total seam multiplicity. -/
def OddFlux (a : Config V E) (f : Mask E) :=
  ∃ t, Valid G a t ∧ flux G a f t ≠ 1

theorem cover_sieve (f : Mask E) :
    G.coverZ f = ∑ a, if Empty G a ∧ ¬ OddFlux G a f then mass G a else 0 := by
  rw [← base_transform, sieve G f Char.trivial Char.trivial]
  simp [Parity,Pass,Empty,OddFlux]

theorem partition :
    G.Z^2 = ∑ a, if Empty G a then mass G a else 0 := by
  rw [← coverZ_base,cover_sieve]
  simp [OddFlux,base_flux]

theorem deficit (f : Mask E) :
    1 - G.coverZ f / G.Z^2 =
    (∑ a, if Empty G a ∧ OddFlux G a f then mass G a else 0) / G.Z^2 := by
  have h : G.Z^2 ≠ 0 := pow_ne_zero _ (ne_of_gt G.Z_pos)
  rw [← div_self h,← sub_div]
  congr 1
  rw [partition, cover_sieve, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hi : Empty G a <;> by_cases ho : OddFlux G a f <;> simp [hi,ho]

def spinSum (A : Finset V) := ∑ s : Spin V, G.weight s * monomial A s

def spinJoint (A B : Finset V) := ∑ s : Spin V, G.weight s * monomial A s * monomial B s

omit [DecidableEq E] in
theorem joint (A B : Finset V) :
    spinJoint G A B * G.Z = transform G (untwisted E) (signs A B) (fun _ => 1) := by
  let W := fun s : Pair V => G.weight s.1 * monomial A s.1 * monomial B s.1 * G.weight s.2
  have h : spinJoint G A B * G.Z = ∑ s, W s := by
    rw [Fintype.sum_prod_type]
    simp only [W,Z,spinJoint, Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  rw [h,← Equiv.sum_comp rotate W,Fintype.sum_prod_type]
  simp only [transform,ordinary_pair,W,mono₁,signs,mul_one]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro t _
  ring

omit [DecidableEq E] in
theorem separate (A B : Finset V) :
    spinSum G A * spinSum G B = transform G (untwisted E) (signs A B) (source B) := by
  let W := fun s : Pair V => (G.weight s.1 * monomial A s.1) * (G.weight s.2 * monomial B s.2)
  have h : spinSum G A * spinSum G B = ∑ s, W s := by
    rw [Fintype.sum_prod_type]
    simp only [W,spinSum,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  rw [h,← Equiv.sum_comp rotate W,Fintype.sum_prod_type]
  simp only [transform,ordinary_pair,W,mono₁,mono₂,signs]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro t _
  ring

def Witness (a : Config V E) (B : Finset V) := ∃ t, Valid G a t ∧ source B t ≠ 1

theorem covariance (A B : Finset V) :
    spinJoint G A B / G.Z - (spinSum G A / G.Z) * (spinSum G B / G.Z) =
    (∑ a, if Parity G a (signs A B) ∧ Witness G a B then mass G a else 0) / G.Z^2 := by
  have hn : G.Z ≠ 0 := ne_of_gt G.Z_pos
  have he : Char (signs A B) := (source_char A).mul (source_char B)
  rw [show spinJoint G A B / G.Z = spinJoint G A B * G.Z / G.Z^2 by field_simp,
    div_mul_div_comm,← sq,← sub_div]
  congr 1
  rw [joint,separate,sieve G _ he Char.trivial,sieve G _ he (source_char B),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hb : Witness G a B
  · have h : ¬ Pass G a (untwisted E) (source B) := by
      simpa [Pass,base_flux,Witness] using hb
    simp [h,hb,show Pass G a (untwisted E) (fun _ => 1) by simp [Pass,base_flux]]
  · have h : Pass G a (untwisted E) (source B) := by
      simpa [Pass,base_flux,Witness] using hb
    simp [h,hb,show Pass G a (untwisted E) (fun _ => 1) by simp [Pass,base_flux]]
end FieldParity
#print axioms FieldParity.cover_sieve
#print axioms FieldParity.partition
#print axioms FieldParity.deficit
#print axioms FieldParity.covariance
