import ConeExterior

/-! Real-field FKG for the physical spins. Uniform control by linear
observables gives the Newman inequality for the two monomials. -/
noncomputable section
open Finset IsingCover FieldParity Real
open scoped Classical
namespace ConeMass
variable {V E : Type} (G : Graph V E)

theorem edge_cross (k : ℝ) (hk : 0 ≤ k) (x y z t : Bool) :
    interaction k x y * interaction k z t ≤
      interaction k (x ⊓ z) (y ⊓ t) * interaction k (x ⊔ z) (y ⊔ t) := by
  unfold interaction
  rw [←exp_add,←exp_add,exp_le_exp]
  cases x <;> cases y <;> cases z <;> cases t <;> simp [spin] <;> linarith

theorem field_cross (h : ℝ) (x y : Bool) :
    field h x * field h y = field h (x ⊓ y) * field h (x ⊔ y) := by
  cases x <;> cases y <;> simp [mul_comm]

variable [Fintype V] [Fintype E]

theorem lattice (hk : ∀ e, 0 ≤ G.K e) (s t : Spin V) :
    G.weight s * G.weight t ≤ G.weight (s ⊓ t) * G.weight (s ⊔ t) := by
  unfold Graph.weight
  rw [mul_mul_mul_comm,mul_mul_mul_comm (∏ v, field (G.h v) ((s ⊓ t) v)),
    ←prod_mul_distrib,←prod_mul_distrib,←prod_mul_distrib,←prod_mul_distrib]
  refine mul_le_mul (le_of_eq (prod_congr rfl ?_)) (prod_le_prod₀ ?_ ?_) ?_ ?_
  · intro v _
    exact field_cross _ _ _
  · intro e _
    unfold interaction
    positivity
  · intro e _
    exact edge_cross _ (hk e) _ _ _ _
  · unfold interaction
    positivity
  unfold field
  positivity

def bil (f g : Spin V → ℝ) :=
  G.Z * (∑ s, G.weight s * (f s * g s)) -
    (∑ s, G.weight s * f s) * (∑ s, G.weight s * g s)

theorem bil_nonneg (hk : ∀ e, 0 ≤ G.K e) {f g : Spin V → ℝ}
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hm : Monotone f) (hn : Monotone g) :
    0 ≤ bil G f g :=
  sub_nonneg.mpr (fkg f g G.weight (fun s => (G.weight_pos s).le) hf hg hm hn (lattice G hk))

theorem bil_symm (f g : Spin V → ℝ) : bil G f g = bil G g f := by
  unfold bil
  simp_rw [mul_comm (g _) (f _)]
  ring

theorem bil_add (f g q : Spin V → ℝ) : bil G (f+g) q = bil G f q + bil G g q := by
  simp only [bil,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
  ring

theorem bil_sub (f g q : Spin V → ℝ) : bil G (f-g) q = bil G f q - bil G g q := by
  simp only [bil,Pi.sub_apply,sub_mul,mul_sub,sum_sub_distrib]
  ring

theorem bil_const (c : ℝ) (q : Spin V → ℝ) : bil G (fun _ => c) q = 0 := by
  unfold bil Graph.Z
  simp_rw [mul_left_comm _ c (q _),←mul_sum,←sum_mul]
  ring

theorem bil_sum (A : Finset V) (f : V → Spin V → ℝ) (q : Spin V → ℝ) :
    bil G (∑ i ∈ A, f i) q = ∑ i ∈ A, bil G (f i) q := by
  induction A using Finset.induction_on with
  | empty => simp [bil]
  | @insert a S ha ih => rw [sum_insert ha,sum_insert ha,bil_add,ih]

end ConeMass
#print axioms ConeMass.lattice
#print axioms ConeMass.bil_nonneg
