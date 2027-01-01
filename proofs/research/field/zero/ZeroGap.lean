import ZeroWind
import ColorSection
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open WindingBand IsingBand Spin
variable {κ h c : ℝ} {r n : ℕ} [NeZero n]

theorem root_test {x z K : ℝ} (hz : 0 < z) (hu : ∀ᶠ t : ℕ in atTop, x^t ≤ K*z^t) :
    x ≤ z := by
  by_contra! h
  have hx := hz.trans h
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ z/x)
    ((div_lt_one hx).mpr h)).const_mul K
  rw [mul_zero] at hl
  obtain ⟨t,ht,he⟩ := (hu.and (hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))).exists
  change K*(z/x)^t < 1 at he
  rw [div_pow,←mul_div_assoc,div_lt_one (by positivity)] at he
  exact he.not_ge ht

theorem Certificate.gap (C : Certificate κ c r) (hk : 0 ≤ κ) (hh : 0 ≤ h)
    (hn : 2*(r+2) < n) {e : Grid n} {l : ℝ} {S : Spectrum n} (D : Data κ h e l S)
    (i : S.Mode) (hi : i ∈ S.modes) : S.val i ≤ exp (-c) := by
  have ha := (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-c)).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr C.pos))).const_mul ((n:ℝ)^2 * exp 1)
  rw [mul_zero] at ha
  apply root_test (K:=2*((n:ℝ)^2 * exp 1)) (exp_pos _)
  filter_upwards [eventually_gt_atTop (2*(r+2)),ha.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with t ht hu
  have he : (n:ℝ)^2 * exp (1 - c*t) = (n:ℝ)^2 * exp 1 * exp (-c)^t := by
    rw [←exp_nat_mul,mul_assoc,←exp_add]
    ring_nf
  have hb : S.val i ^ t ≤ S.trace t :=
    single_le_sum (f:=fun j => S.val j ^ t) (fun j hj => pow_nonneg (S.nonneg j hj) _) hi
  apply hb.trans
  rw [mul_assoc 2,←he]
  exact C.trace hk hh hn ht D (he.trans_le hu.le)

theorem spectrum (hk : 0 < κ) (hs : Summable (two κ 0)) :
    ∃ (N : ℕ) (c : ℝ), 0 < c ∧ ∀ (n : ℕ) [NeZero n], N < n →
      ∀ h : ℝ, 0 ≤ h → ∃ l S, Data κ h (physicalGrid n) l S ∧
        (∀ i ∈ S.modes, S.val i ≤ exp (-c)) ∧
        ∀ t : ℕ, N < t → (n:ℝ)^2 * exp (1 - c*t) ≤ 1/4 →
          S.trace t ≤ 2*((n:ℝ)^2 * exp (1 - c*t)) := by
  obtain ⟨R,d,C⟩ := (finite_iff hk.le).mp hs
  refine ⟨2*(R+2),d,C.pos,?_⟩
  intro a _ ha H hh
  obtain ⟨l,S,D⟩ := data_exists (by omega : 3 ≤ a) hk H (physicalGrid a)
  exact ⟨l,S,D,C.gap hk.le hh ha D,fun _ ht => C.trace hk.le hh ha ht D⟩

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.root_test
#print axioms FieldParity.Local.Zero.Certificate.gap
#print axioms FieldParity.Local.Zero.spectrum
