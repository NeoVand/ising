import SlabConverseGap
import ShiftLoss

/-! Symmetric transfer powers in the presence of an external field. -/
noncomputable section
namespace FieldParity.Local.Zero.Biased
open Finset IsingBand WindingBand Real
open scoped Classical
variable {n : ℕ} [NeZero n]

def g (κ h : ℝ) (x : Finset (Mom n)) :=
  exp (κ * (∑ i, ∑ j ∈ (Spin.square n).adj i, Spin.spin x i * Spin.spin x j) / 4 + h * (∑ i, Spin.spin x i) / 2)

def transfer (n : ℕ) [NeZero n] (κ h : ℝ) : Matrix (Finset (Mom n)) (Finset (Mom n)) ℝ :=
  Matrix.of fun x y => g κ h x / g κ h y * Mat n κ h x y

theorem transfer_symm (κ h : ℝ) : (transfer n κ h).transpose = transfer n κ h := by
  ext x y
  simp only [Matrix.transpose_apply,transfer,Matrix.of_apply,g,Mat,Spin.step,←exp_sub,←exp_add]
  have he : (∑ i, Spin.spin y i * Spin.spin x i) = ∑ i, Spin.spin x i * Spin.spin y i :=
    sum_congr rfl fun i _ => mul_comm _ _
  rw [he]
  congr 1
  ring

theorem transfer_power (κ h : ℝ) (t : ℕ) (x y : Finset (Mom n)) :
    (transfer n κ h ^ t) x y = (transfer n κ h ^ t) y x := by
  have he : (transfer n κ h ^ t).transpose = transfer n κ h ^ t := by
    rw [Matrix.transpose_pow,transfer_symm]
  exact congrArg (fun A => A y x) he

theorem converted (κ h : ℝ) (t : ℕ) (x y : Finset (Mom n)) :
    (transfer n κ h ^ t) x y = g κ h x / g κ h y * Spin.strip (Mat n κ h) t x y := by
  have hp (z : Finset (Mom n)) : 0 < g κ h z := exp_pos _
  induction t generalizing x with
  | zero =>
    by_cases h : x = y
    · subst x; simp [Spin.strip,(hp y).ne']
    simp [Spin.strip,h]
  | succ t ih =>
    rw [pow_succ',Matrix.mul_apply,Spin.strip,mul_sum]
    apply sum_congr rfl
    intro z _
    rw [ih,transfer,Matrix.of_apply]
    have hz := hp z
    have h' := hp y
    field_simp

theorem transfer_pair (κ h : ℝ) (t : ℕ) (x y : Finset (Mom n)) :
    Spin.strip (Mat n κ h) t x y * Spin.strip (Mat n κ h) t y x = ((transfer n κ h ^ t) x y)^2 := by
  rw [sq,transfer_power κ h t x y]
  conv_rhs => lhs; rw [transfer_power κ h t y x]
  rw [converted,converted]
  have hx : 0 < g κ h x := exp_pos _
  have hy : 0 < g κ h y := exp_pos _
  field_simp

theorem transfer_trace (κ h : ℝ) (j : ℕ) :
    Matrix.trace (transfer n κ h ^ j) = shiftedZ κ h j (0 : Mom n) := by
  rw [unshifted,Spin.periodicZ,Matrix.trace]
  apply sum_congr rfl
  intro x _
  have hx : 0 < g κ h x := exp_pos _
  rw [Matrix.diag_apply,converted,div_self hx.ne',one_mul]

end FieldParity.Local.Zero.Biased
#print axioms FieldParity.Local.Zero.Biased.transfer_pair
#print axioms FieldParity.Local.Zero.Biased.transfer_trace

