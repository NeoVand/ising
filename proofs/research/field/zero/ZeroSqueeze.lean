import ZeroModeFloor
import RenewDrop
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open FieldTower WindingBand IsingBand IsingTower
variable {κ a : ℝ}

theorem excess_upper (hk : 0 < κ) (ha : a < axial hk) :
    ∀ᶠ n in atTop, base κ 0 n - FieldTower.bulk κ 0 ≤ scale a n := by
  rcases lt_or_ge a 0 with h|h
  · have ht := (converges κ 0).sub_const (FieldTower.bulk κ 0)
    rw [sub_self] at ht
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
    exact hn.le.trans (one_le_exp_iff.mpr (mul_nonneg (neg_nonneg.mpr h.le) (Nat.cast_nonneg _)))
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  filter_upwards [pressure_fast hk (h.trans_lt hb) hb',
    absorb (C:=6*exp 1) hb 0,eventually_ge_atTop (1:ℕ)] with n hn ht hn'
  apply hn.2.trans
  apply (div_le_self (by positivity) (by exact_mod_cast hn' : (1:ℝ) ≤ n)).trans
  apply le_trans _ ht
  rw [scale,pow_zero,mul_one,mul_assoc,←exp_add]
  exact le_of_eq (by ring_nf)

theorem all_bounds (hk : 0 < κ) (ha : a < axial hk) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {e : Grid n} {l : ℝ} {S : Spectrum n},
      Data κ 0 e l S → ∀ i ∈ S.modes, S.val i ≤ exp (-a) := by
  rcases lt_or_ge 0 a with h|h
  · exact all_modes hk h ha
  filter_upwards with n
  intro _ e l S D i hi
  exact (D.le_one i hi).trans (one_le_exp_iff.mpr (neg_nonneg.mpr h))

/-- Physical spectrum at every sufficiently large side. The conclusion
requires both bounds on the same list, with all multiplicities kept. -/
def Section (κ a b : ℝ) (n : ℕ) :=
  ∃ (_inst : NeZero n) (l : ℝ) (S : Spectrum n), Data κ 0 (physicalGrid n) l S ∧
    (∀ i ∈ S.modes, S.val i ≤ exp (-a)) ∧ ∃ i ∈ S.modes, exp (-b) < S.val i

theorem rates_of_seen (hk : 0 < κ) (hs : ∀ b > axial hk, seen κ b) :
    Rate (fun n => base κ 0 n - FieldTower.bulk κ 0) (axial hk) ∧
    ∀ a < axial hk, ∀ b > axial hk, ∀ᶠ n in atTop, Section κ a b n := by
  refine ⟨⟨fun _ ha => excess_upper hk ha,?_⟩,?_⟩
  · intro b hb
    obtain ⟨a,ha,h⟩ := exists_between hb
    exact excess_lower hk h (hs a ha)
  intro a ha b hb
  filter_upwards [all_bounds hk ha,hs b hb,eventually_ge_atTop (3:ℕ)] with n hu hl hn
  have hn' : NeZero n := ⟨by omega⟩
  obtain ⟨l,S,D⟩ := data_exists hn hk 0 (physicalGrid n)
  exact ⟨hn',l,S,D,hu D,hl D⟩

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.excess_upper
#print axioms FieldParity.Local.Zero.all_bounds
#print axioms FieldParity.Local.Zero.rates_of_seen
