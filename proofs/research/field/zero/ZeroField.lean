import RenewWick
import ZeroSparse
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

variable [Fintype V] [Fintype E] (G : Graph V E)
variable {B : V → Finset V} {h a : ℝ}

/-- A paired site pays a²/2, a field site pays a/2. Distinct
points must be outside one another's balls. -/
theorem sparse_field (hk : ∀ i, 0 ≤ G.K i) (hh : ∀ v, G.h v = 0)
    (hp : 0 ≤ h) (ha : 0 < a) (hs : small G B (a^2/2))
    (hm : ∀ x, (∑ y, avg G (pair x y)) * tanh h ≤ a/2)
    (S : Finset V) (ht : Sparse B S) : avg (liftH G h) S ≤ a^S.card := by
  have h₀ := gks₁ G hk (fun v => (hh v).ge)
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|⟨x,hx⟩
    · rw [he,card_empty,pow_zero,avg,div_le_one (liftH G h).Z_pos]
      exact (le_abs_self _).trans (sum_bound _ _)
    let T := S.erase x
    have hT : T ⊂ S := erase_ssubset hx
    have hsub : T ⊆ univ \ B x := by
      intro y hy
      obtain ⟨he,hy⟩ := mem_erase.mp hy
      exact mem_sdiff.mpr ⟨mem_univ _,ht x hx y hy he.symm⟩
    have hb := (sum_le_sum_of_subset_of_nonneg (f:=fun y => avg G (pair x y))
      hsub (fun _ _ _ => h₀ _)).trans (hs x)
    apply (wick_field G hk hh hp hx).trans
    rw [show S.card = T.card + 1 from (card_erase_add_one hx).symm,pow_succ]
    have h₁ := ih T hT (ht.sub hT.1)
    have h₂ := mul_le_mul (hm x) h₁ (gks₁ (liftH G h) hk (fun _ => hp) _) (by positivity)
    apply le_trans (add_le_add le_rfl h₂)
    apply le_of_mul_le_mul_left _ ha
    rw [mul_add,mul_sum]
    apply le_trans (add_le_add _ le_rfl)
    · exact (show (∑ y ∈ T, a^T.card * avg G (pair x y)) + a*(a/2*a^T.card)
          ≤ a*(a^T.card*a) by
        rw [←mul_sum]
        exact (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ a^T.card))
          le_rfl).trans_eq (by ring))
    apply sum_le_sum
    intro y hy
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (h₀ _)
    have hu := ih (T.erase y) (ssubset_trans (erase_ssubset hy) hT)
      (ht.sub ((erase_subset _ _).trans hT.1))
    exact (mul_le_mul_of_nonneg_left hu ha.le).trans_eq
      (by rw [←pow_succ',card_erase_add_one hy])

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.sparse_field
