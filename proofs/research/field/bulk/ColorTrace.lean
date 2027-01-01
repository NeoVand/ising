import ColorSharp
import ShiftPerron
noncomputable section
open IsingCover IsingCover.Periodic IsingWind IsingWind.Flat TilePressure
open Real Finset Filter Topology
open scoped Classical
namespace FieldColor

open Spin WindingBand IsingBand

theorem ratio_log {x y l a b : ℝ} {t : ℕ} (ht : 0 < t) (ha : 0 < a)
    (hl : 0 < l) (hx : 0 ≤ x) (hy : 0 ≤ y) (he : y ≤ x)
    (hd : log (l^t * (1+x))/(t*a) - log (l^(2*t) * (1+y))/(2*t*a) ≤ b) :
    log (1+x) ≤ (2*(t:ℝ)*a)*b := by
  have hp : 0 < 1+x := by positivity
  have hq : 0 < 1+y := by positivity
  rw [log_mul (by positivity) hp.ne',log_mul (by positivity) hq.ne',log_pow,log_pow,
    Nat.cast_mul,Nat.cast_ofNat] at hd
  have hb := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (2*(t:ℝ)*a))
  rw [mul_sub, mul_div_cancel₀ _ (by positivity),
    show 2*(t:ℝ)*a=2*(t*a) by ring,mul_assoc,mul_div_cancel₀ _ (by positivity)] at hb
  rw [mul_assoc (2:ℝ) t]
  linarith [log_le_log hq (add_le_add_right he 1)]

variable {n : ℕ} [NeZero n] {k h l : ℝ} {e : WindingBand.Grid n} {S : Spectrum n}

theorem log_trace (hk : 0 ≤ k) (hh : h ≠ 0) (hn : 3 ≤ n) (D : Data k h e l S)
    {t : ℕ} (ht : 0 < t) :
    log (1+S.trace t) ≤ (2*(t:ℝ)*n^2)*(2*exp (-2*|h|)^t/(1-exp (-2*|h|))) := by
  let : NeZero t := ⟨ht.ne'⟩
  have hd := cylinder (m:=t) hk hh hn
  change log (periodicZ (Mat n k h) t) / ((t:ℝ)*n^2) -
    log (periodicZ (Mat n k h) (2*t)) / (2*t*n^2) ≤ _ at hd
  rw [D.Z,D.Z] at hd
  exact ratio_log ht (by positivity) D.pos (S.trace_nonneg _) (S.trace_nonneg _)
    (D.trace_doubling t) hd

end FieldColor
#print axioms FieldColor.ratio_log
#print axioms FieldColor.log_trace
