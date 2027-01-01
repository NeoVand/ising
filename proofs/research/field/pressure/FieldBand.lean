import Band

/-!
A positive two-moment criterion for the momentum-resolved spectrum.
The inputs are traces, with no condition on individual spin overlaps.
-/
noncomputable section
open Finset Real IsingBand
open scoped Classical
namespace FieldBand

theorem isolate {S T a L r : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (he : a ≤ S)
    (hm : T ≤ a*S) (h₁ : |S-L| ≤ r) (h₂ : |T-L^2| ≤ r^2) :
    |a-L| ≤ r ∧ S-a ≤ 2*r := by
  have hs := (abs_le.mp h₁).2
  have hi : (L-r)*(L+r) ≤ a*(L+r) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (show S ≤ L+r by linarith) ha)
    nlinarith only [hm,(abs_le.mp h₂).1]
  have h : L-r ≤ a := by
    by_cases hp : 0 < L+r
    · exact (mul_le_mul_iff_of_pos_right hp).mp hi
    · linarith
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by linarith⟩

variable {n : ℕ} (S : Spectrum n)
def sector (q : Mom n) := S.modes.filter (fun i => S.mom i = q)
def moment (q : Mom n) (t : ℕ) := ∑ i ∈ sector S q, S.val i ^ t

theorem in_sector (q : Mom n) : S.pick q ∈ sector S q :=
  mem_filter.mpr ⟨S.pick_mem q,S.pick_mom q⟩

theorem bound (q : Mom n) :
    moment S q (2*n) ≤ S.rho q ^ n * moment S q n := by
  unfold moment
  rw [mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hi,hq⟩ := mem_filter.mp hi
  have h := S.largest i hi
  rw [hq] at h
  rw [two_mul,pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (S.nonneg i hi) h _)
    (pow_nonneg (S.nonneg i hi) _)

theorem maximal (q : Mom n) {L r : ℝ} (hr : 0 ≤ r)
    (h₁ : |moment S q n - L| ≤ r) (h₂ : |moment S q (2*n) - L^2| ≤ r^2) :
    |S.rho q ^ n - L| ≤ r ∧
    (∑ i ∈ (sector S q).erase (S.pick q), S.val i ^ n) ≤ 2*r := by
  have he : S.rho q ^ n ≤ moment S q n := by
    apply Finset.single_le_sum (f:=fun i => S.val i ^ n) _ (in_sector S q)
    exact fun i hi => pow_nonneg (S.nonneg i (mem_filter.mp hi).1) _
  have ha : 0 ≤ S.rho q ^ n := pow_nonneg (S.nonneg _ (S.pick_mem q)) _
  have ht := isolate hr ha he (bound S q) h₁ h₂
  rw [sum_erase_eq_sub (in_sector S q)]
  exact ht

theorem gap_except_pick {g r : ℝ} {L : Mom n → ℝ} (hr : 0 ≤ r)
    (he : 2*r ≤ exp (-g)^n)
    (h₁ : ∀ q, |moment S q n - L q| ≤ r)
    (h₂ : ∀ q, |moment S q (2*n) - L q^2| ≤ r^2) (hn : n ≠ 0)
    {i : S.Mode} (hi : i ∈ S.modes) (h : exp (-g) < S.val i) :
    i = S.pick (S.mom i) := by
  by_contra hne
  have hh := (maximal S (S.mom i) hr (h₁ _) (h₂ _)).2
  have hmem : i ∈ (sector S (S.mom i)).erase (S.pick (S.mom i)) :=
    mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hi,rfl⟩⟩
  have hb := single_le_sum (f:=fun i => S.val i ^ n)
    (fun j hj => pow_nonneg (S.nonneg j (mem_filter.mp (mem_erase.mp hj).2).1) n) hmem
  exact (not_lt.mpr ((hb.trans hh).trans he)) (pow_lt_pow_left₀ h (exp_pos _).le hn)

theorem sparse {g r : ℝ} {L : Mom n → ℝ} (hr : 0 ≤ r)
    (he : 2*r ≤ exp (-g)^n)
    (h₁ : ∀ q, |moment S q n - L q| ≤ r)
    (h₂ : ∀ q, |moment S q (2*n) - L q^2| ≤ r^2) (hn : n ≠ 0) :
    S.Sparse g := by
  intro i hi j hj hij h k
  exact (gap_except_pick S hr he h₁ h₂ hn hi h).trans
    ((congrArg S.pick hij).trans (gap_except_pick S hr he h₁ h₂ hn hj k).symm)

end FieldBand
#print axioms FieldBand.isolate
#print axioms FieldBand.bound
#print axioms FieldBand.maximal
#print axioms FieldBand.gap_except_pick
#print axioms FieldBand.sparse
