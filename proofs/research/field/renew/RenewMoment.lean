import RenewMomentTail

/-! Summation by parts gives a bounded prefactor even as the tail
exponent tends to zero. Work on finite samples first, to avoid any
assumption on the total mass of the infinite expansion. -/
noncomputable section
namespace FieldParity.Local.Zero
open IsingCover Finset Real Filter Topology IsingWind.Flat
open scoped Classical
variable {κ h c : ℝ} {x : Cubic}

private theorem moment_budget (c : ℝ) (k : ℕ) :
    (exp (c/2*(k+1)) - exp (c/2*k)) * exp (1-c*(k+1)) =
      exp (1-c/2-c/2*k) - exp (1-c/2-c/2*(k+1)) := by
  rw [sub_mul,← exp_add,← exp_add]
  ring_nf

theorem clipped_moment {I : Type} (T : Finset I) (n : I → ℕ) (w : I → ℝ)
    (hc : 0 < c) (h0 : ∑ z ∈ T, w z ≤ 1)
    (ht : ∀ s : ℕ, (∑ z ∈ T with s ≤ n z, w z) ≤ exp (1-c*s)) (k : ℕ) :
    (∑ z ∈ T, exp (c/2*(min (n z) k : ℕ)) * w z) ≤
      1 + exp (1-c/2) - exp (1-c/2-c/2*k) := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    let d := exp (c/2*((k+1:ℕ):ℝ)) - exp (c/2*k)
    have hd : 0 ≤ d := sub_nonneg.mpr (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ k) (half_pos hc).le))
    have hb := mul_le_mul_of_nonneg_left (ht (k+1)) hd
    have he : d * exp (1-c*((k+1:ℕ):ℝ)) =
        exp (1-c/2-c/2*k) - exp (1-c/2-c/2*((k+1:ℕ):ℝ)) := by
      simpa only [Nat.cast_succ,d] using moment_budget c k
    rw [he,sum_filter,mul_sum] at hb
    apply le_trans _ ((add_le_add ih hb).trans_eq (by ring))
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro z _
    by_cases hz : k+1 ≤ n z
    · rw [ite_eq_left hz,min_eq_right hz,min_eq_right (by omega : k ≤ n z)]
      unfold d
      exact le_of_eq (by ring)
    rw [ite_eq_right hz,min_eq_left (by omega : n z ≤ k+1),min_eq_left (by omega : n z ≤ k),
      mul_zero,add_zero]

theorem bulk_size_moment (hk : 0 ≤ κ) (hh : 0 ≤ h) (hx : x ≠ 0) (hc : 0 < c)
    (hf : ∀ Λ, FiniteTail (boxNet h (cubicK κ) Λ) c) :
    Summable (fun z : Source x => exp ((c/2)*z.val.sites.card) * z.val.weight κ h) ∧
    (∑' z : Source x, exp ((c/2)*z.val.sites.card) * z.val.weight κ h) ≤
      1 + exp (1-c/2) := by
  let n := fun z : Source x => z.val.sites.card
  let w := fun z : Source x => z.val.weight κ h
  have bound (S : Finset (Source x)) :
      (∑ z ∈ S, exp ((c/2)*n z) * w z) ≤ 1 + exp (1-c/2) := by
    have h0 := (source_upper hk hh hx S).trans (step_bound hk hh x)
    have hb := clipped_moment S n w hc h0 (fun s => bulk_size_tail hk hh hx hf s S) (S.sup n)
    apply le_trans _ (hb.trans (sub_le_self _ (exp_pos _).le))
    exact le_of_eq (sum_congr rfl fun z hz => by rw [min_eq_left (le_sup hz)])
  have hs := summable_of_sum_le (f:=fun z : Source x => exp ((c/2)*n z) * w z)
    (fun z => mul_nonneg (exp_pos _).le (z.val.pos_weight hk hh)) bound
  exact ⟨hs,hs.tsum_le_of_sum_le bound⟩

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.bulk_size_moment
#print axioms FieldParity.Local.Zero.clipped_moment
