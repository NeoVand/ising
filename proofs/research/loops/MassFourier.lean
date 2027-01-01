import MassReflection
import MassAmplitude
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
open Finset Filter Real
noncomputable section
namespace Spin

/-! # Uniform Fourier control from the actual infinite-volume Gibbs law

A multiplier bounded by exp(s*(|y|+|z|)) includes the complex Fourier
characters throughout the corresponding momentum tube. -/

variable {p u z : ℝ}

theorem bulk_cov_nonneg (G : Net Site) (hu : 0 ≤ u) (hz : 0 < z) (i j : Site) :
    0 ≤ bulkCov G u z i j := by
  apply ge_of_tendsto (bulk_cov_limit G hu hz i j)
  filter_upwards with s
  have h0 (a : Site) : (0 : Fn Site) ≤ hit {a} := by
    intro B; change 0 ≤ hit _ B; unfold hit; split <;> norm_num
  exact sub_nonneg.mpr (box_fkg G hu hz (Subset.refl _) (mono_hit _) (mono_hit _) (h0 i) (h0 j))

def widthR (x : Site) := max x.2.1.natAbs x.2.2.natAbs

theorem width_step (i j : Site) (h : j ∈ cubic.adj i) :
    widthR i ≤ widthR j + 1 := by
  obtain ⟨a,ha,rfl⟩ := mem_map.mp h
  change widthR i ≤ widthR (i+a)+1
  simp only [steps3,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [widthR] <;> omega

def lineCorr (u z : ℝ) (k : ℕ) (d : ℤ × ℤ) :=
  bulkRho cubic u z (axis 0) (k,d)

def widthL (d : ℤ × ℤ) : ℝ := (d.1.natAbs : ℝ) + (d.2.natAbs : ℝ)

theorem transverse (hr : Regime p u z) (k : ℕ) (d : ℤ × ℤ) :
    |lineCorr u z k d| ≤ exp (-(log 2)/2 * widthL d) := by
  let X : Site := (k,d)
  have hz := bulk_cov_pos cubic hr.interaction.le hr.occupied (axis 0)
  have hp : 0 ≤ lineCorr u z k d :=
    div_nonneg (bulk_cov_nonneg _ hr.interaction.le hr.occupied _ _) hz.le
  have h : lineCorr u z k d ≤ (1/2:ℝ)^(widthR X) :=
    (div_le_iff₀ hz).mpr (bulk_decay cubic hr (axis 0) widthR rfl width_step _ X le_rfl)
  have hh : widthL d ≤ 2 * (widthR X:ℝ) := by
    unfold widthL widthR X
    exact_mod_cast (show d.1.natAbs + d.2.natAbs ≤ 2 * max d.1.natAbs d.2.natAbs by omega)
  rw [abs_of_nonneg hp]
  refine h.trans ?_
  rw [one_div,← exp_log (by norm_num : (0:ℝ) < (2:ℝ)⁻¹),← exp_nat_mul,log_inv]
  exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hh (log_pos (by norm_num : (1:ℝ) < 2)).le])

def tubeSize (a : ℝ) := (log 2)/4*a

theorem tube_bound (hr : Regime p u z) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (k : ℕ) (d : ℤ × ℤ) :
    exp (tubeSize a * widthL d) * |lineCorr u z k d| ≤
    exp (-((1-a)*axialMass u z) * k) * exp (-tubeSize a * widthL d) := by
  let x := -axialMass u z * k
  let y := -(log 2)/2 * widthL d
  have h1 : |lineCorr u z k d| ≤ exp x := reflected_envelope hr k d
  have h2 : |lineCorr u z k d| ≤ exp y := transverse hr k d
  have h3 : |lineCorr u z k d| ≤ exp ((1-a)*x+a*y) := by
    rcases le_total x y with h|h
    · exact h1.trans (exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left h ha.le]))
    · exact h2.trans (exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ha1)]))
  refine (mul_le_mul_of_nonneg_left h3 (exp_pos _).le).trans_eq ?_
  rw [← exp_add,← exp_add]
  unfold x y tubeSize
  congr 1
  ring

theorem sum_majorant (b : ℝ) (hb : 0 < b) :
    Summable (fun d => exp (-b * widthL d)) := by
  have h : Summable (fun n : ℤ => exp (-b * n.natAbs)) := by
    have ht : Summable (fun n : ℕ => exp (-b * n)) := by
      simp_rw [mul_comm (-b),exp_nat_mul]
      exact summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (by linarith))
    simpa only [summable_int_iff_summable_nat_and_neg,Int.natAbs_neg,Int.natAbs_natCast,
      and_self] using ht
  simp only [widthL,mul_add,exp_add]
  exact h.mul_of_nonneg h (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)

def fourierTerm (u z : ℝ) (k : ℕ) (w : ℤ × ℤ → ℂ) (d : ℤ × ℤ) :=
  w d * (lineCorr u z k d : ℂ)

theorem fourier_tube (hr : Regime p u z) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (k : ℕ) (w : ℤ × ℤ → ℂ)
    (hw : ∀ d, ‖w d‖ ≤ exp (tubeSize a * widthL d)) :
    Summable (fourierTerm u z k w) ∧
    ‖∑' d, fourierTerm u z k w d‖ ≤
      exp (-((1-a)*axialMass u z) * k) * ∑' d, exp (-tubeSize a * widthL d) := by
  have hs : 0 < tubeSize a := by
    unfold tubeSize
    have ht : 0 < log 2 := log_pos (by norm_num)
    positivity
  have hm := (sum_majorant _ hs).mul_left (exp (-((1-a)*axialMass u z) * k))
  have h (d) : ‖fourierTerm u z k w d‖ ≤
      exp (-((1-a)*axialMass u z) * k) * exp (-tubeSize a * widthL d) := by
    rw [fourierTerm,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (hw d) (abs_nonneg _)).trans (tube_bound hr ha ha1 k d)
  have hv := Summable.of_norm_bounded hm h
  refine ⟨hv,(norm_tsum_le_tsum_norm hv.norm).trans ((hv.norm.tsum_le_tsum h hm).trans_eq ?_)⟩
  rw [tsum_mul_left]

end Spin

#print axioms Spin.bulk_cov_nonneg
#print axioms Spin.width_step
#print axioms Spin.transverse
#print axioms Spin.tube_bound
#print axioms Spin.sum_majorant
#print axioms Spin.fourier_tube
