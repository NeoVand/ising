import CloseFlatPower

/-! Fold in the periodic graph, after embedding each of the two
translated free tests separately. The transverse torus need only
accommodate one cube at a time, even when the two images overlap. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open FieldGlue.Box IsingBand WindingBand
open Slabs (mir reflect)
open scoped Classical Fin.CommRing
variable {κ : ℝ} {r n t : ℕ} [NeZero n] [NeZero t] {z : Cubic}

theorem torus_fold (hk : 0 < κ) (hn : 2*(r+2) < n) (ht : 2*(r+2) < t)
    (hz : z ∈ shell r) (w : Plane n n) (o : Pt t n n) :
    test κ r z ^ 2 ≤ avg (lattice t w κ 0)
      (pair o (torusMove w o ((2*(r+1)) • axis 0))) := by
  obtain ⟨x,hx,hu,he⟩ := forward_mark (κ:=κ) hz
  have ha : x + mir x = (2*(r+1)) • axis 0 := by
    change x + reflect x = _
    ext i
    by_cases hi : i = 0
    · subst i
      simp [reflect,axis,hu]
      ring
    simp [axis,reflect,hi]
  let G := lattice t w κ 0
  let p := torusMove w o x
  have hl := periodic_dominates hk.le ht hn hn w o hx
  have hr := periodic_dominates hk.le ht hn hn w p (mirror_cube hx)
  have hb : test κ r x ≤ avg G (pair p (torusMove w p (mir x))) := (mirror_test x).trans_le hr
  rw [he,sq,←ha,←move_add]
  apply (mul_le_mul hl hb (local_nonneg _ _ le_rfl (cubic_pos hk.le) _ _)
    (gks₁ G (fun _ => hk.le) (fun _ => le_rfl) _)).trans
  exact join_pair G (fun _ => hk.le) (fun _ => le_rfl) o p _

theorem torus_fold_many (hk : 0 < κ) (hn : 2*(r+2) < n) (ht : 2*(r+2) < t)
    (hz : z ∈ shell r) (w : Plane n n) (o : Pt t n n) (k : ℕ) :
    (test κ r z ^ 2)^k ≤ avg (lattice t w κ 0)
      (pair o (torusMove w o ((2*(r+1)*k) • axis 0))) := by
  let G := lattice t w κ 0
  induction k with
  | zero =>
    simp only [pow_zero,Nat.mul_zero,zero_smul,move_zero]
    have he : spinSum G ∅ = G.Z := by simp [spinSum,monomial,Graph.Z]
    change 1 ≤ avg G (pair o o)
    rw [pair,ite_eq_left rfl,avg,he,div_self G.Z_pos.ne']
  | succ k ih =>
    let p := torusMove w o ((2*(r+1)*k) • axis 0)
    have ha := torus_fold hk hn ht hz w p
    rw [pow_succ,Nat.mul_succ,add_smul,←move_add]
    exact (mul_le_mul ih ha (sq_nonneg _) (gks₁ G (fun _ => hk.le) (fun _ => le_rfl) _)).trans
      (join_pair G (fun _ => hk.le) (fun _ => le_rfl) _ p _)

theorem torus_fold_rate {b : ℝ} (hk : 0 < κ) (hn : 2*(r+2) < n) (hz : z ∈ shell r)
    (hu : exp (-b)^(r+1) < test κ r z) {e : WindingBand.Grid n} {l : ℝ} {S : Spectrum n}
    (D : Data κ 0 e l S) : ∃ i ∈ S.modes, exp (-b) < S.val i := by
  have hd : exp (-b)^(2*(r+1)) < test κ r z ^ 2 := by
    rw [Nat.mul_comm 2,pow_mul]
    exact pow_lt_pow_left₀ hu (by positivity) (by norm_num : 2 ≠ 0)
  apply obstruction D hd
  filter_upwards [eventually_gt_atTop (r+2)] with k hk'
  let a := 2*(r+1)*k
  have ha : r+2 < a := hk'.trans_le (Nat.le_mul_of_pos_left _ (by omega))
  let _ : NeZero a := ⟨by omega⟩
  have ht := torus_fold_many hk hn (show 2*(r+2) < a+a by omega) hz (0:Mom n) 0 k
  change (test κ r z ^ 2)^k ≤ avg (lattice (a+a) (0:Mom n) κ 0)
    (pair 0 (torusMove 0 0 (a • axis 0))) at ht
  rw [antipode_site_move] at ht
  change (test κ r z ^ 2)^(2*k) ≤ 8 * WindingBand.deficit κ 0 (2*a) (0:Mom n)
  rw [two_mul a,Nat.mul_comm 2 k,pow_mul]
  have h := (pow_le_pow_left₀ (pow_nonneg (sq_nonneg _) _) ht 2).trans
    (antipodal hk.le (by omega) _)
  linarith only [h,sq_nonneg ((test κ r z ^ 2)^k)]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.torus_fold
#print axioms FieldParity.Local.Zero.torus_fold_many
#print axioms FieldParity.Local.Zero.torus_fold_rate
