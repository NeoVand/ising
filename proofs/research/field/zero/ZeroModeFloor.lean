import ZeroFloor
import ZeroTrial
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open FieldTower WindingBand IsingBand IsingTower
variable {κ a b : ℝ} {n : ℕ} [NeZero n] {e : Grid n} {l : ℝ} {S : Spectrum n}

theorem pays (D : Data κ 0 e l S) (i : S.Mode) (hi : i ∈ S.modes) :
    S.val i ^ n ≤ 4 * WindingBand.deficit κ 0 n (0 : Mom n) := by
  by_cases h : WindingBand.deficit κ 0 n (0 : Mom n) ≤ 1/4
  · have hs : S.val i ^ n ≤ S.trace n :=
      single_le_sum (f:=fun j => S.val j ^ n) (fun j hj => pow_nonneg (S.nonneg j hj) _) hi
    linarith only [hs,D.small h le_rfl,S.trace_nonneg n]
  linarith only [not_le.mp h,pow_le_one₀ (S.nonneg i hi) (D.le_one i hi) (n:=n)]

theorem pays_pressure (D : Data κ 0 e l S) (hp : FieldTower.bulk κ 0 ≤ first κ 0 n)
    (i : S.Mode) (hi : i ∈ S.modes) :
    S.val i ^ n ≤ 8*(n:ℝ)^3*(base κ 0 n - FieldTower.bulk κ 0) := by
  have h := pays D i hi
  rw [←D.first,FieldTower.flux] at h
  have ht := add_one_le_exp (-(2*(n:ℝ)^3*(base κ 0 n - first κ 0 n)))
  linarith only [ht,h,mul_le_mul_of_nonneg_left hp (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3)]

def seen (κ a : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {e : Grid n} {l : ℝ} {S : Spectrum n},
    Data κ 0 e l S → ∃ i ∈ S.modes, exp (-a) < S.val i

theorem excess_lower (hk : 0 < κ) (hab : a < b) (hs : seen κ a) :
    ∀ᶠ n in atTop, scale b n ≤ base κ 0 n - FieldTower.bulk κ 0 := by
  filter_upwards [hs,first_bulk hk,absorb (C:=8) hab 3,eventually_ge_atTop (3:ℕ)]
    with n h hp hl hn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨p,U,H⟩ := data_exists hn hk 0 (physicalGrid n)
  obtain ⟨i,hi,hs⟩ := h H
  have hx : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 8*(n:ℝ)^3)).mp
  apply hl.trans
  rw [scale,mul_comm,exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le hs.le _).trans (pays_pressure H hp i hi)

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.pays
#print axioms FieldParity.Local.Zero.pays_pressure
#print axioms FieldParity.Local.Zero.excess_lower
