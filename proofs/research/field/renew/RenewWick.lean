import RenewWickStep
import RenewWickInsert

/-! The two-point kernel in the field Wick bound is entirely at zero
field. Only the unpaired spin averages use the perturbed measure. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real
open scoped Classical
variable {V E : Type} [DecidableEq V]
variable [Fintype V] [Fintype E] (G : Graph V E)
namespace FieldStep

theorem initial (hk : ∀ i, 0 ≤ G.K i) (hh : ∀ v, G.h v = 0) (x : V) :
    Bound (spinSum G) (fun y => avg G (pair x y)) 0 x := by
  intro S
  rw [zero_mul,add_zero]
  by_cases hx : x ∈ S
  · have hone : avg G (pair x x) = 1 := by
      have hz : spinSum G ∅ = G.Z := by simp [spinSum,monomial,Graph.Z]
      simp [pair,avg,hz,G.Z_pos.ne']
    have hu := single_le_sum (f:=fun y => spinSum G (flip y S) * avg G (pair x y))
      (fun _ _ => mul_nonneg (numerator_nn G hk (fun v => (hh v).ge) _)
        (gks₁ G hk (fun v => (hh v).ge) _)) hx
    rwa [hone,mul_one] at hu
  apply (wick_sum G hk hh x hx (Subset.refl S)).trans
  exact le_of_eq (sum_congr rfl fun _ _ => mul_comm _ _)

theorem expanded (hk : ∀ i, 0 ≤ G.K i) (hh : ∀ v, G.h v = 0)
    {h : ℝ} (hp : 0 ≤ h) (x : V) (D : Finset V) :
    Bound (spinSum (active G h D)) (fun y => avg G (pair x y))
      ((∑ y ∈ D, avg G (pair x y)) * tanh h) x := by
  induction D using Finset.induction_on with
  | empty =>
    rw [none_active G h hh,sum_empty,zero_mul]
    exact initial G hk hh x
  | @insert z D hz ih =>
    rw [increase G h hz,Finset.sum_insert hz,add_comm,add_mul]
    have hn : ∀ v, 0 ≤ (active G h D).h v := by
      intro v
      exact ite_nonneg hp le_rfl
    exact transfer (numerator_nn (active G h D) hk hn) (fun _ => gks₁ G hk (fun v => (hh v).ge) _)
      (cosh_pos _).le (Suscept.tanh_nn hp) z ih

end FieldStep

theorem wick_field (hk : ∀ i, 0 ≤ G.K i) (hh : ∀ v, G.h v = 0) {h : ℝ} (hp : 0 ≤ h)
    {T : Finset V} {x : V} (hx : x ∈ T) :
    avg (liftH G h) T ≤
      (∑ y ∈ T.erase x, avg (liftH G h) ((T.erase x).erase y) * avg G (pair x y)) +
      (∑ y, avg G (pair x y)) * tanh h * avg (liftH G h) (T.erase x) := by
  have he := FieldStep.expanded G hk hh hp x univ
  rw [FieldStep.all_active] at he
  have ht := he (T.erase x)
  rw [show flip x (T.erase x) = T by simp [flip,hx]] at ht
  apply (div_le_div_of_nonneg_right ht (liftH G h).Z_pos.le).trans
  rw [add_div,sum_div,mul_div_assoc]
  apply add_le_add _ le_rfl
  apply sum_le_sum
  intro y hy
  rw [flip,ite_eq_left hy,mul_div_right_comm]
  exact le_rfl

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.FieldStep.expanded
#print axioms FieldParity.Local.Zero.wick_field
