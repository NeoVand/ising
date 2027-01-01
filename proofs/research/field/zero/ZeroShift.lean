import ZeroFiniteGap
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

variable [Fintype V] [Fintype E] (G : Graph V E)

def raised (d : V → ℝ) (U : Finset V) : Graph V E :=
  {G with h := fun v => G.h v + if v ∈ U then d v else 0}

omit [Fintype V] [Fintype E] in
theorem raised_empty (d : V → ℝ) : raised G d ∅ = G := by simp [raised]

theorem raised_insert (d : V → ℝ) {U : Finset V} {x : V} (hx : x ∉ U) (A : Finset V) :
    spinSum (raised G d (insert x U)) A =
    cosh (d x)*spinSum (raised G d U) A +
      sinh (d x)*spinSum (raised G d U) (flip x A) := by
  unfold spinSum
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro s _
  have he : (raised G d (insert x U)).weight s =
      (cosh (d x) + sinh (d x)*spin (s x)) * (raised G d U).weight s := by
    rw [Graph.weight,Graph.weight,←mul_assoc]
    congr 1
    rw [←mul_prod_erase univ _ (mem_univ x),←mul_prod_erase univ
      (fun v => field ((raised G d U).h v) (s v)) (mem_univ x),←mul_assoc]
    congr 1
    · have he : cosh (d x) + sinh (d x)*spin (s x) = field (d x) (s x) := by
        cases s x <;> simp [field,spin,cosh_eq,sinh_eq] <;> ring
      rw [he]
      simp only [raised,field,mem_insert_self,ite_true,ite_eq_right hx,add_zero,
        add_mul,exp_add]
      ring
    exact prod_congr rfl (fun y hy => by simp [raised,(mem_erase.mp hy).1])
  rw [he,flip_eval]
  ring

theorem normalized_field (H : Graph V E) (hk : ∀ e, 0 ≤ H.K e) (hh : ∀ v, 0 ≤ H.h v)
    (hl : ∀ A, avg H A ≤ avg G A) (a b : V → ℝ) (ha : ∀ v, 0 ≤ a v) (hab : ∀ v, a v ≤ b v)
    (U A : Finset V) :
    spinSum (raised H a U) A / H.Z ≤
    spinSum (raised G b U) A / G.Z := by
  induction U using Finset.induction_on generalizing A with
  | empty =>
    rw [raised_empty,raised_empty]
    exact hl A
  | @insert x U hx ih =>
    rw [raised_insert _ _ hx,raised_insert _ _ hx,add_div,add_div,
      mul_div_assoc,mul_div_assoc,mul_div_assoc,mul_div_assoc]
    have h (B : Finset V) : 0 ≤ spinSum (raised H a U) B / H.Z :=
      div_nonneg (FieldStep.numerator_nn (raised H a U) hk
        (fun v => add_nonneg (hh v) (ite_nonneg (ha v) le_rfl)) B) H.Z_pos.le
    exact add_le_add (mul_le_mul (cosh_le_cosh.mpr (by rw [abs_of_nonneg (ha x),abs_of_nonneg ((ha x).trans (hab x))]; exact hab x))
      (ih A) (h A) (cosh_pos _).le) (mul_le_mul (sinh_le_sinh.mpr (hab x))
      (ih _) (h _) (sinh_nonneg_iff.mpr ((ha x).trans (hab x))))

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.raised_insert
#print axioms FieldParity.Local.Zero.normalized_field
