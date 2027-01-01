import OverlapTube
import ShiftRepresentatives

/-! Exponentially decaying real-space covariances give a jointly
holomorphic Fourier transform with a bound uniform in time. -/
noncomputable section
open Metric Set Filter Real WindingBand IsingBand
namespace SpinOverlap
namespace Bulk

def size (u : Offset) : ℝ := |(u.1:ℝ)| + |(u.2:ℝ)|
def envelope (a K : ℝ) (u : Offset) := K * exp (-a * size u)
def angle (z : Plane) (u : Offset) : ℝ := z.1.re*u.1 + z.2.re*u.2
def phase (z : Plane) (u : Offset) : ℂ := z.1*u.1 + z.2*u.2
def term (C : ℕ → Offset → ℝ) (t : ℕ) (u : Offset) (z : Plane) :=
  C t u * Real.cos (angle z u)
def fourier (C : ℕ → Offset → ℝ) (t : ℕ) (z : Plane) := ∑' u, term C t u z
def wave (C : ℕ → Offset → ℝ) (t : ℕ) (u : Offset) (z : Plane) :=
  (C t u:ℂ) * Complex.cos (phase z u)
def transform (C : ℕ → Offset → ℝ) (t : ℕ) (z : Plane) := ∑' u, wave C t u z

structure Decay (a K : ℝ) (C : ℕ → Offset → ℝ) : Prop where
  rate : 0 < a
  constant : 0 ≤ K
  bounds : ∀ t u, 0 ≤ C t u ∧ C t u ≤ envelope (2*a) K u

variable {C : ℕ → Offset → ℝ} {a K : ℝ}

theorem summable (ha : 0 < a) (K : ℝ) : Summable (envelope a K) := by
  have h : Summable (fun i : ℤ => exp (-a * |(i:ℝ)|)) := by
    have hn := summable_exp_nat_mul_iff.2 (neg_lt_zero.mpr ha)
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor <;> simpa [mul_comm _ (-a)] using hn
  have hh := h.mul_of_nonneg h (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)
  unfold envelope
  simpa only [size,mul_add,exp_add] using hh.mul_left K

theorem cosine (x : ℂ) : ‖Complex.cos x‖ ≤ exp |x.im| := by
  rw [Complex.cos,norm_div,Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).2
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_exp_mul_I,Complex.norm_exp_mul_I,Complex.neg_im,neg_neg]
  linarith only [exp_le_exp.2 (neg_le_abs x.im),exp_le_exp.2 (le_abs_self x.im)]

theorem strip {z : Plane} (hz : z ∈ ball 0 a) (u : Offset) :
    |(phase z u).im| ≤ a * size u := by
  have h : ‖z‖ ≤ a := by simpa using (mem_ball.1 hz).le
  rw [Prod.norm_def] at h
  simp only [phase,Complex.add_im,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,
    mul_zero,zero_add,size,mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_mul_of_nonneg_right ((Complex.abs_im_le_norm _).trans (max_le_iff.mp h).1)
      (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_right ((Complex.abs_im_le_norm _).trans (max_le_iff.mp h).2)
      (abs_nonneg _)

theorem shrink (u : Offset) : envelope (2*a) K u * exp (a * size u) = envelope a K u := by
  rw [envelope,envelope,mul_assoc,←exp_add]
  congr 2
  ring

theorem Decay.major (H : Decay a K C) (t : ℕ) (u : Offset) :
    C t u ≤ envelope a K u := by
  rw [←shrink]
  refine (H.bounds t u).2.trans (le_mul_of_one_le_right
    ((H.bounds t u).1.trans (H.bounds t u).2) (one_le_exp_iff.2 ?_))
  exact mul_nonneg H.rate.le (add_nonneg (abs_nonneg _) (abs_nonneg _))

theorem Decay.real_bound (H : Decay a K C) (t : ℕ) (u : Offset) (z : Plane) :
    |term C t u z| ≤ C t u := by
  rw [term,abs_mul,abs_of_nonneg (H.bounds t u).1]
  exact mul_le_of_le_one_right (H.bounds t u).1 (abs_cos_le_one _)

theorem Decay.complex_bound (H : Decay a K C) (t : ℕ) (u : Offset)
    (z : Plane) (hz : z ∈ ball 0 a) : ‖wave C t u z‖ ≤ envelope a K u := by
  rw [wave,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (H.bounds t u).1,
    ←shrink]
  exact mul_le_mul (H.bounds t u).2 ((cosine _).trans (exp_le_exp.2 (strip hz u)))
    (norm_nonneg _) ((H.bounds t u).1.trans (H.bounds t u).2)

theorem Decay.extension (H : Decay a K C) (t : ℕ) :
    DifferentiableOn ℂ (transform C t) (ball 0 a) := by
  apply normal isOpen_ball (summable H.rate K) _ (H.complex_bound t)
  intro u
  unfold wave phase Complex.cos
  fun_prop

theorem Decay.bound (H : Decay a K C) (t : ℕ) {z : Plane} (hz : z ∈ ball 0 a) :
    ‖transform C t z‖ ≤ ∑' u, envelope a K u := by
  have hs := summable H.rate K
  have hm := fun u => H.complex_bound t u _ hz
  have hs' := hs.of_nonneg_of_le (fun u => norm_nonneg _) hm
  exact (norm_tsum_le_tsum_norm hs').trans (hs'.tsum_le_tsum hm hs)

theorem real_value (C : ℕ → Offset → ℝ) (t : ℕ) {z : Plane} (hz : Flat z) :
    transform C t z = fourier C t z := by
  have he (u : Offset) : phase z u = angle z u := by
    apply Complex.ext <;> simp [phase,angle,hz.1,hz.2]
  rw [transform,fourier,Complex.ofReal_tsum]
  exact tsum_congr fun u => by simp [wave,he,term]

theorem Decay.hs (H : Decay a K C) (t : ℕ) (z : Plane) : Summable (fun u => term C t u z) :=
  (summable H.rate K).of_norm_bounded fun u => by
    rw [Real.norm_eq_abs]
    exact (H.real_bound t u z).trans (H.major t u)

theorem Decay.continuous (H : Decay a K C) (t : ℕ) : Continuous (fourier C t) := by
  apply continuous_tsum (u:=envelope a K)
  · intro u
    unfold term angle
    fun_prop
  · exact summable H.rate K
  · intro u z
    rw [Real.norm_eq_abs]
    exact (H.real_bound t u z).trans (H.major t u)

theorem Decay.origin (H : Decay a K C) (t : ℕ) : C t 0 ≤ fourier C t 0 := by
  have h (u : Offset) : term C t u 0 = C t u := by simp [term,angle]
  rw [← h]
  exact Summable.le_tsum (H.hs t 0) _ (fun u _ => (h u).symm ▸ (H.bounds t u).1)

end Bulk
end SpinOverlap
#print axioms SpinOverlap.Bulk.Decay.extension
#print axioms SpinOverlap.Bulk.Decay.bound
#print axioms SpinOverlap.Bulk.real_value
#print axioms SpinOverlap.Bulk.Decay.continuous
#print axioms SpinOverlap.Bulk.Decay.origin
