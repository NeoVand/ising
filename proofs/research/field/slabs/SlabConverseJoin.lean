import SlabConversePatch

/-! Lower spin bounds by concatenating arbitrarily many finite free test boxes. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open FieldGlue.Box
open scoped Classical Fin.CommRing
variable {κ : ℝ}

theorem join_pair {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph V E) (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v) (x y z : V) :
    avg G (pair x y) * avg G (pair y z) ≤ avg G (pair x z) := by
  have hu := gks₂ G hk hh (pair x y) (pair y z)
  have he : spinJoint G (pair x y) (pair y z) = spinSum G (pair x z) := by
    apply sum_congr rfl
    intro s _
    rw [Suscept.pair_eval,Suscept.pair_eval,Suscept.pair_eval]
    cases hy : s y <;> simp [spin]
  rw [cov,he] at hu
  exact sub_nonneg.mp hu

variable {d R t n : ℕ} [NeZero t] [NeZero n]

theorem concatenate (hk : 0 ≤ κ) (hR : d ≤ R)
    (hn : 2*(R+1) < n) (ht : 2*(R+1) < t)
    (w : Plane n n) (o : Pt t n n) (k : ℕ) :
    (momentAt 0 (cubicK κ) (pair (d • axis 0) 0) (cube R))^k ≤
      avg (lattice t w κ 0) (pair o (torusMove w o ((d*k) • axis 0))) := by
  let G := lattice t w κ 0
  induction k with
  | zero =>
    simp only [pow_zero,Nat.mul_zero,zero_smul,move_zero]
    have he : spinSum G ∅ = G.Z := by simp [spinSum,monomial,Graph.Z]
    change 1 ≤ avg G (pair o o)
    rw [pair,ite_eq_left rfl,avg,he,div_self G.Z_pos.ne']
  | succ k ih =>
    let a := torusMove w o ((d*k) • axis 0)
    have he : d • axis 0 ∈ cube R := by
      rw [cube_mem,dilate_radius]
      norm_num [axis,radius]
      exact hR
    have ha := periodic_dominates hk ht hn hn w a he
    have hp := local_nonneg 0 (cubicK κ) le_rfl (cubic_pos hk) (pair (d • axis 0) 0) (cube R)
    rw [pow_succ,Nat.mul_succ,add_smul,←move_add]
    exact (mul_le_mul ih ha hp (gks₁ G (fun _ => hk) (fun _ => le_rfl) _)).trans
      (join_pair G (fun _ => hk) (fun _ => le_rfl) _ a _)

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.join_pair
#print axioms FieldParity.Local.Zero.concatenate

