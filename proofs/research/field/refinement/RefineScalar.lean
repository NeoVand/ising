import MomentWidth

/-! A lower enclosure that also uses the sum of squares of the remaining
terms. It can be applied to an entire sector or to its Perron summand. -/
noncomputable section
open Real
namespace MomentInterval
variable {a s t : ℝ}

def quad (s t : ℝ) := (s + √(2*t-s^2))/2
def sharp (s t : ℝ) := if s^2 < 2*t then quad s t else t/s

theorem quad_le (ha : 0 ≤ a) (hs : a ≤ s) (ht : t ≤ a*s)
    (hr : t ≤ a^2 + (s-a)^2) (h : s^2 < 2*t) : quad s t ≤ a := by
  have hp : 0 < s := by
    apply lt_of_le_of_ne (ha.trans hs)
    intro hz
    rw [← hz,mul_zero] at ht
    linarith [sq_nonneg s]
  have hx : 0 ≤ 2*a-s := by
    apply nonneg_of_mul_nonneg_right _ hp
    nlinarith only [h,ht]
  unfold quad
  have hk : √(2*t-s^2) ≤ 2*a-s := sqrt_le_iff.mpr ⟨hx,by nlinarith only [hr]⟩
  linarith

theorem sharp_le (ha : 0 ≤ a) (hs : a ≤ s) (ht : t ≤ a*s)
    (hr : t ≤ a^2 + (s-a)^2) : sharp s t ≤ a := by
  unfold sharp
  split
  · exact quad_le ha hs ht hr (by assumption)
  · rcases (ha.trans hs).eq_or_lt with h|h
    · rw [← h,div_zero]
      exact ha
    · exact (div_le_iff₀ h).mpr ht

theorem ratio_le_sharp (hs : 0 ≤ s) (ht : t ≤ s^2) : t/s ≤ sharp s t := by
  rw [sharp]
  split
  · rename_i h
    have hp : 0 < s := lt_of_le_of_ne hs (by intro e;rw [← e] at h ht;norm_num at h ht;linarith)
    have hr : √(2*t-s^2) ≤ s := sqrt_le_iff.mpr ⟨hs,by linarith⟩
    have he := mul_le_mul_of_nonneg_left hr (sqrt_nonneg (2*t-s^2))
    rw [← sq,sq_sqrt (by linarith : 0 ≤ 2*t-s^2)] at he
    rw [div_le_iff₀ hp,quad]
    nlinarith only [he]
  · exact le_rfl

theorem sharp_remainder (s t : ℝ) :
    t ≤ (sharp s t)^2 + (s-sharp s t)^2 := by
  unfold sharp
  split
  · rename_i h
    unfold quad
    nlinarith only [sq_sqrt (show 0 ≤ 2*t-s^2 by linarith)]
  · rename_i h
    nlinarith only [sq_nonneg (s-2*(t/s)),not_lt.mp h]

theorem sharp_mono (hs : a ≤ s) (ha : 0 ≤ a) (ht : 0 ≤ t) (hu : t ≤ a^2) :
    t/s ≤ sharp a t := by
  apply le_trans _ (ratio_le_sharp ha hu)
  rcases ha.eq_or_lt with he|he
  · have hz : t = 0 := by rw [← he] at hu; linarith
    simp [hz]
  exact div_le_div_of_nonneg_left ht he hs

end MomentInterval
#print axioms MomentInterval.quad_le
#print axioms MomentInterval.sharp_le
#print axioms MomentInterval.ratio_le_sharp
#print axioms MomentInterval.sharp_remainder
#print axioms MomentInterval.sharp_mono

