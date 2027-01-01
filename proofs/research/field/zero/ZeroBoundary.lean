import ZeroWick
import OpeningSusceptWalk
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

def flip (x : V) (T : Finset V) := if x ∈ T then T.erase x else insert x T

theorem flip_sub {x : V} {T U : Finset V} (hx : x ∈ U) (ht : T ⊆ U) : flip x T ⊆ U := by
  unfold flip
  split
  · exact (erase_subset _ _).trans ht
  exact insert_subset hx ht

theorem flip_eval (x : V) (T : Finset V) (s : Spin V) :
    monomial (flip x T) s = spin (s x) * monomial T s := by
  unfold flip monomial
  split
  · rename_i hi
    have ht := mul_prod_erase T (fun v => spin (s v)) hi
    rw [← ht,←mul_assoc]
    cases s x <;> simp [spin]
  · rename_i hi
    rw [prod_insert hi]

variable [Fintype V] [Fintype E] (G : Graph V E)

theorem wick_sum (hk : ∀ i, 0 ≤ G.K i) (hh : ∀ v, G.h v = 0)
    (x : V) {U T : Finset V} (hx : x ∉ U) (ht : T ⊆ U) :
    spinSum G (flip x T) ≤ ∑ y ∈ U, avg G (pair x y) * spinSum G (flip y T) := by
  have hm := G.Z_pos
  have hp := gks₁ G hk (fun v => (hh v).ge)
  have hn : x ∉ T := fun h => hx (ht h)
  have hu := wick G hk hh (show x ∈ insert x T by simp)
  rw [erase_insert hn] at hu
  apply (div_le_div_iff_of_pos_right hm).mp
  rw [sum_div,flip,ite_eq_right hn]
  apply hu.trans
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun y => avg G (pair x y) *
    spinSum G (flip y T) / G.Z) ht (fun y _ _ => by
      rw [mul_div_assoc]
      exact mul_nonneg (hp _) (hp _)))
  apply sum_le_sum
  intro y hy
  rw [flip,ite_eq_left hy,mul_div_assoc,mul_comm]
  exact le_rfl

variable [DecidableEq E]

theorem restore_flip {i : E} {S : Finset E} (hi : i ∉ S) (x : V) (T : Finset V) :
    spinSum (onSet G (insert i S)) (flip x T) =
      cosh (G.K i) * spinSum (onSet G S) (flip x T) +
      sinh (G.K i) * spinSum (onSet G S) (flip x (flip (G.src i) (flip (G.dst i) T))) := by
  rw [sum_insert G hi]
  congr 2
  unfold spinJoint spinSum
  apply sum_congr rfl
  intro s _
  simp only [flip_eval,foot_eval]
  ring

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.flip_eval
#print axioms FieldParity.Local.Zero.wick_sum
#print axioms FieldParity.Local.Zero.restore_flip
