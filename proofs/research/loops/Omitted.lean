import Diagonal

/-! Compare two finite pressure estimators without a dispersion hypothesis.
The positive trace discarded by the momentum estimator competes with
the negative leading error of the rectangular estimator. -/
open IsingDiagonal
noncomputable section
namespace IsingOmitted

def estimate (x : Box) (B : ℝ) := x.cyl-2*B/x.V

structure Trace (x : Box) (U T : ℝ) : Prop where
  vol : 0 < x.V
  nonneg : 0 ≤ U
  twice : 0 ≤ T ∧ T ≤ U^2
  at_n : x.V*(x.cube-x.cyl) = Real.log (1+U)
  at_2n : 2*x.V*(x.long-x.cyl) = Real.log (1+T)

variable {x : Box} {B U T e : ℝ}

theorem difference (h : Trace x U T) :
    x.V*(estimate x B-x.hat) =
    2*(Real.log (1+U)-B)-3/2*Real.log (1+T) := by
  have ht : x.V*(2*B/x.V) = 2*B := by field_simp [h.vol.ne']
  unfold estimate Box.hat
  linarith [h.at_n,h.at_2n]

theorem log_remainder {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t-Real.log (1+t) ∧ t-Real.log (1+t) ≤ t^2 := by
  have h : 0 < 1+t := by linarith
  have a := Real.log_le_sub_one_of_pos h
  have b := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at b
  have c := mul_le_mul_of_nonneg_right b h.le
  rw [sub_mul,inv_mul_cancel₀ h.ne'] at c
  constructor <;> linarith [mul_le_mul_of_nonneg_right a ht]

theorem envelope (h : Trace x U T) :
    0 ≤ 2*(U-B)-x.V*(estimate x B-x.hat) ∧
    2*(U-B)-x.V*(estimate x B-x.hat) ≤ 7/2*U^2 := by
  rw [difference h]
  obtain ⟨a,b⟩ := log_remainder h.nonneg
  have c := Real.log_nonneg (show 1 ≤ 1+T by linarith [h.twice.1])
  have d := (log_remainder h.twice.1).1
  constructor <;> linarith [h.twice.2]

theorem competition (h : Trace x U T) (g : Box.Inputs x e) :
    |2*x.V*(estimate x B-x.bulk) + x.diag - 4*(U-B)| ≤ 15*e+7*U^2 := by
  obtain ⟨a,b⟩ := envelope (B:=B) h
  obtain ⟨c,d⟩ := abs_le.mp (Box.tower g)
  obtain ⟨f,i⟩ := abs_le.mp (Box.first_diagonal g)
  rw [abs_le]
  constructor <;> linarith [sq_nonneg U]

theorem outperform (h : Trace x U T) (g : Box.Inputs x e)
    (lo : 7*U^2 < 4*(U-B)) (hi : 4*(U-B) < 2*x.diag-30*e) :
    |estimate x B - x.bulk| < |x.hat - x.bulk| := by
  obtain ⟨a,b⟩ := envelope (B:=B) h
  obtain ⟨c,d⟩ := abs_le.mp (Box.tower g)
  obtain ⟨f,i⟩ := abs_le.mp (Box.first_diagonal g)
  have l : x.hat < estimate x B :=
    (mul_lt_mul_iff_right₀ h.vol).mp (by linarith)
  have r : estimate x B+x.hat < 2*x.bulk :=
    (mul_lt_mul_iff_right₀ h.vol).mp (by linarith)
  rw [abs_of_neg (show x.hat-x.bulk < 0 by linarith), abs_lt]
  constructor <;> linarith

theorem worse (h : Trace x U T) (g : Box.Inputs x e)
    (hi : 2*x.diag+30*e+7*U^2 < 4*(U-B)) (hd : 15*e < x.diag) :
    x.bulk < estimate x B ∧ |x.hat - x.bulk| < |estimate x B - x.bulk| := by
  have l := (Box.opposite_signs g hd).1
  have a := (envelope (B:=B) h).2
  obtain ⟨c,d⟩ := abs_le.mp (Box.tower g)
  obtain ⟨f,i⟩ := abs_le.mp (Box.first_diagonal g)
  have r : 2*x.bulk < estimate x B+x.hat :=
    (mul_lt_mul_iff_right₀ h.vol).mp (by linarith)
  have t : x.bulk < estimate x B := by linarith
  refine ⟨t,?_⟩
  rw [abs_of_neg (sub_neg.mpr l),abs_of_pos (sub_pos.mpr t)]
  linarith

end IsingOmitted
#print axioms IsingOmitted.difference
#print axioms IsingOmitted.log_remainder
#print axioms IsingOmitted.envelope
#print axioms IsingOmitted.competition
#print axioms IsingOmitted.outperform
#print axioms IsingOmitted.worse

