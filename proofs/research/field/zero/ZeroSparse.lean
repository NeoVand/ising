import ZeroWick
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

def Sparse (B : V → Finset V) (S : Finset V) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → y ∉ B x

omit [DecidableEq V] in
theorem Sparse.sub {B : V → Finset V} {S T : Finset V} (hs : Sparse B S) (ht : T ⊆ S) :
    Sparse B T := fun x hx y hy => hs x (ht hx) y (ht hy)

variable [Fintype V] [Fintype E] (G : Graph V E)

def small (B : V → Finset V) (q : ℝ) :=
  ∀ x, ∑ y ∈ univ \ B x, avg G (pair x y) ≤ q

theorem spin_sparse (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, G.h v = 0)
    {B : V → Finset V} {q : ℝ} (hq : 0 ≤ q) (hc : small G B q)
    (n : ℕ) {S : Finset V} (hs : Sparse B S) (hn : S.card = 2*n) :
    avg G S ≤ q^n := by
  have hp := gks₁ G hk (fun v => (hh v).ge)
  induction n generalizing S with
  | zero =>
    rw [pow_zero,avg,div_le_one G.Z_pos]
    exact (le_abs_self _).trans (sum_bound G _)
  | succ n ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    apply (wick G hk hh hx).trans
    have hsub : S.erase x ⊆ univ \ B x := by
      intro y hy
      obtain ⟨he,hy⟩ := mem_erase.mp hy
      exact mem_sdiff.mpr ⟨mem_univ _,hs x hx y hy he.symm⟩
    rw [pow_succ]
    have hu := (sum_le_sum_of_subset_of_nonneg (f:=fun y => avg G (pair x y))
      hsub (fun _ _ _ => hp _)).trans (hc x)
    apply le_trans _ (mul_le_mul_of_nonneg_left hu (pow_nonneg hq n))
    rw [mul_sum]
    apply sum_le_sum
    intro y hy
    apply mul_le_mul_of_nonneg_right _ (hp _)
    apply ih (hs.sub ((erase_subset _ _).trans (erase_subset _ _)))
    rw [card_erase_of_mem hy,card_erase_of_mem hx]
    omega

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.Sparse.sub
#print axioms FieldParity.Local.Zero.spin_sparse
