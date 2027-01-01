import ShiftMass
noncomputable section
open Real Finset Filter IsingBand FieldBand Spin
namespace WindingBand
theorem count_scalar {L r S T : ℝ} (hr : 0 < r) (h : 2*r ≤ L)
    (h₁ : |S-L| ≤ r) (h₂ : |T-L^2| ≤ r^2) (h₃ : T ≤ S^2) :
    1 ≤ S^2/T ∧ S^2/T ≤ 1+4*r/L := by
  obtain ⟨h₄,h₅⟩ := abs_le.mp h₁
  have hb := (abs_le.mp h₂).1
  have hl : 0 < L := by linarith
  have hy : 0 < L-r := by linarith
  have hz : (L-r)*(L+r) ≤ T := by nlinarith
  have ht : 0 < T := lt_of_lt_of_le (by positivity) hz
  refine ⟨(one_le_div ht).mpr h₃,?_⟩
  calc
    _ ≤ (L+r)^2/((L-r)*(L+r)) :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0 ≤ S)
        (by linarith : S ≤ L+r) 2) ht.le).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hz)
    _ = (L+r)/(L-r) := by field_simp
    _ ≤ _ := by
      rw [show 1+4*r/L = (L+4*r)/L by field_simp,div_le_div_iff₀ hy hl]
      nlinarith


variable {n : ℕ}
theorem moment_square (S : Spectrum n) (q : Mom n) (t : ℕ) :
    moment S q (2*t) ≤ (moment S q t)^2 := by
  unfold FieldBand.moment
  rw [sq,sum_mul]
  apply sum_le_sum
  intro i hi
  rw [two_mul,pow_add]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (f:=fun j => S.val j ^ t)
      (fun j hj => pow_nonneg (S.nonneg j (mem_filter.mp hj).1) _) hi)
    (pow_nonneg (S.nonneg i (mem_filter.mp hi).1) _)

theorem Result.count [NeZero n] {k h m b d g l : ℝ} {S : Spectrum n} {D : Dispersion n}
    (H : Result k h m b d g D l S) (hs : 2*rate b n ≤ rate d n)
    {q : Mom n} (hq : q ∈ D.Q) (hw : D.ω q ≤ d) :
    1 ≤ (moment S q n)^2 / moment S q (2*n) ∧
    (moment S q n)^2 / moment S q (2*n) ≤ 1+4*rate (b-d) n := by
  have he : rate d n ≤ D.principal n q := by
    simp only [Dispersion.principal,hq,↓reduceIte]
    exact rate_anti hw n
  obtain ⟨ha,hb⟩ := count_scalar (rate_pos b n) (hs.trans he) (H.pressure_modes.first q)
    (H.pressure_modes.second q) (moment_square S q n)
  have hr : 4*rate (b-d) n = 4*rate b n / rate d n := by
    unfold rate
    rw [mul_div_assoc,←exp_sub]
    congr 2
    ring
  rw [hr]
  exact ⟨ha,hb.trans (add_le_add_right
    (div_le_div_of_nonneg_left (by have := rate_pos b n; positivity) (rate_pos d n) he) _)⟩
end WindingBand
#print axioms WindingBand.count_scalar
#print axioms WindingBand.moment_square
#print axioms WindingBand.Result.count
