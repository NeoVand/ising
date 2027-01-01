import RenewDropEdge

/-! A check at one length suffices at every subsequent doubling.
The edge envelope decreases even before division by the length. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}
open FieldTower FieldGlue.Box WindingBand IsingBand
variable {a : ℝ} {t n m r : ℕ}

theorem edge_double (ha : 0 ≤ a) (hn : 1 ≤ n)
    (hs : (n:ℝ)^2 * seamEnvelope a n ≤ 1/8) :
    ((2*n:ℕ):ℝ)^2 * seamEnvelope a (2*n) ≤ 1/8 ∧ seamEnvelope a (2*n) ≤ seamEnvelope a n := by
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have he : (196:ℝ) ≤ 196 * exp (4*a) * (n:ℝ)^6 := by
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp))
    exact le_mul_of_one_le_right (by norm_num) (one_le_exp_iff.mpr (by positivity))
  have hu : 256 * exp (-a*n) ≤ 1 := by
    have hl : 196 * exp (-a*n) ≤ seamEnvelope a n :=
      mul_le_mul_of_nonneg_right he (exp_pos _).le
    have hh := hl.trans ((le_mul_of_one_le_left (by unfold seamEnvelope; positivity)
      (one_le_pow₀ (n:=2) hp)).trans hs)
    linarith
  have hb : 4 * seamEnvelope a (2*n) ≤ seamEnvelope a n := by
    calc
      _ = 256 * exp (-a*n) * seamEnvelope a n := by
        unfold seamEnvelope
        push_cast
        rw [show -a*(2*(n:ℝ)) = -a*n + -a*n by ring,exp_add]
        ring
      _ ≤ seamEnvelope a n := mul_le_of_le_one_left (by unfold seamEnvelope; positivity) hu
  constructor
  · push_cast
    apply le_trans _ hs
    linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (n:ℝ))]
  linarith only [hb,show 0 ≤ seamEnvelope a (2*n) by unfold seamEnvelope; positivity]

theorem edge_step (hk : 0 < κ) (hn : 5 ≤ n)
    (hs : (n:ℝ)^2 * seamEnvelope (lengthRate hk (le_refl 0) (axis 0)) n ≤ 1/8) :
    0 ≤ base κ 0 n - base κ 0 (2*n) ∧
    base κ 0 n - base κ 0 (2*n) ≤ 3*seamEnvelope (lengthRate hk (le_refl 0) (axis 0)) n/n := by
  have hu := edge_cost hk hn
  have ht : 2*((n-1)/2-2+2) < n := by omega
  obtain ⟨hl,h⟩ := box_shell hk ht ((mul_le_mul_of_nonneg_left hu (sq_nonneg (n:ℝ))).trans hs)
  exact ⟨hl,h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by norm_num)) (Nat.cast_nonneg _))⟩

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.edge_double
#print axioms FieldParity.Local.Zero.edge_step
