import ZeroBoundary

/-! Exact insertion of one longitudinal field into a finite spin sum. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real
open scoped Classical
variable {V E : Type} [DecidableEq V]

def liftH {V E : Type} (G : Graph V E) (h : ℝ) : Graph V E :=
  {G with h := fun _ => h}

namespace FieldStep
variable (G : Graph V E) (h : ℝ)

def active (D : Finset V) : Graph V E :=
  {G with h := fun z => if z ∈ D then h else 0}

theorem none_active (hh : ∀ v, G.h v = 0) : active G h ∅ = G := by
  have he : (fun _ : V => (0:ℝ)) = G.h := funext (fun v => (hh v).symm)
  simp only [active,notMem_empty,ite_false,he]

variable [Fintype V] [Fintype E]

omit [Fintype E] in
theorem all_active : active G h univ = liftH G h := by
  simp [active,liftH]

theorem active_weight (D : Finset V) (s : Spin V) :
    (active G h D).weight s = (∏ v ∈ D, field h (s v)) *
      ∏ i, interaction (G.K i) (s (G.src i)) (s (G.dst i)) := by
  unfold Graph.weight
  congr 1
  rw [← prod_subset (subset_univ D)]
  · exact prod_congr rfl fun i hi => by simp [active,hi]
  · exact fun i _ hi => by simp [active,hi,field]

theorem increase {D : Finset V} {z : V} (hz : z ∉ D) :
    spinSum (active G h (insert z D)) =
      fun S => cosh h * (spinSum (active G h D) S +
        tanh h * spinSum (active G h D) (flip z S)) := by
  funext S
  unfold spinSum
  rw [mul_sum,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro s _
  have h1 : field h (s z) = cosh h + sinh h * spin (s z) := by
    cases s z <;> simp [field,spin,cosh_eq,sinh_eq] <;> ring
  rw [active_weight,active_weight,prod_insert hz,h1,flip_eval,tanh_eq_sinh_div_cosh]
  have := cosh_pos h
  field_simp

theorem numerator_nn (hk : ∀ i, 0 ≤ G.K i) (hp : ∀ z, 0 ≤ G.h z) (T : Finset V) :
    0 ≤ spinSum G T := by
  have hw := gks₁ G hk hp T
  rw [avg,le_div_iff₀ G.Z_pos,zero_mul] at hw
  exact hw

end FieldStep
end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.FieldStep.increase
