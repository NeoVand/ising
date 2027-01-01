import ZeroMatch
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open FieldTower IsingBand WindingBand
variable {κ : ℝ} {n r : ℕ}

theorem all_first (hk : 0 < κ) (hn : 3 ≤ n) : FieldTower.bulk κ 0 ≤ first κ 0 n := by
  have dec (m : ℕ) (hm : 3 ≤ m) : base κ 0 (2*m) ≤ base κ 0 m :=
    (descent hk hm).1.trans (descent hk hm).2
  let u := fun k : ℕ => 2^k*(2*n)
  have h (k : ℕ) : base κ 0 (u k) ≤ first κ 0 n := by
    induction k with
    | zero => simpa [u] using (descent hk hn).1
    | succ k ih =>
      have ht : 2*n ≤ u k := Nat.le_mul_of_pos_left _ (by positivity)
      rw [show u (k+1) = 2*u k by unfold u; rw [pow_succ',mul_assoc]]
      exact (dec _ (by omega)).trans ih
  have ht : Tendsto u atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
    exact fun j => Nat.le_mul_of_pos_right _ (by omega)
  exact le_of_tendsto ((converges κ 0).comp ht) (Eventually.of_forall h)

theorem pressure_floor (hk : 0 < κ) (hn : 2*(2*(r+1)+1) < n) :
    exp (-(shellEstimate κ r + shellWidth r)*n) / (8*(n:ℝ)^3) ≤
      base κ 0 n - FieldTower.bulk κ 0 := by
  have : NeZero n := ⟨by omega⟩
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨l,S,D⟩ := data_exists (by omega : 3 ≤ n) hk 0 (physicalGrid n)
  obtain ⟨i,hi,hv,_,_,hu⟩ := bracket hk hn D
  have h : exp (-(shellEstimate κ r + shellWidth r)) ≤ S.val i :=
    (exp_le_exp.mpr (by linarith only [hu] : -(shellEstimate κ r + shellWidth r) ≤
      log (S.val i))).trans_eq (exp_log hv)
  rw [div_le_iff₀ (by positivity),mul_comm _ (n:ℝ),exp_nat_mul,mul_comm _ (8*_)]
  exact (pow_le_pow_left₀ (exp_pos _).le h n).trans (pays_pressure D (all_first hk (by omega)) i hi)

theorem uniform_gap {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {κ : ℝ} (hk : 0 < κ) {e : Grid n} {l : ℝ}
      {S : Spectrum n}, Data κ 0 e l S → ∃ i ∈ S.modes, 0 < S.val i ∧
        (∀ j ∈ S.modes, S.val j ≤ S.val i) ∧ |-log (S.val i) - axial hk| < ε := by
  obtain ⟨R,hR⟩ := (shell_width_small hε).exists
  filter_upwards [eventually_gt_atTop (2*(2*(R+1)+1))] with n hn
  intro _ K hk e l S D
  obtain ⟨i,hi,hp,hm,hu⟩ := gap_window hk hn D
  exact ⟨i,hi,hp,hm,hu.trans_lt hR⟩

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.all_first
#print axioms FieldParity.Local.Zero.pressure_floor
#print axioms FieldParity.Local.Zero.uniform_gap
