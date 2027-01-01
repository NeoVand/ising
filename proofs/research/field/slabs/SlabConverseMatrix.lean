import SlabConversePath
import ShiftLoss

/-! Symmetric transfer powers in the zero-field gauge. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingBand WindingBand Real
open scoped Classical
variable {n : ℕ} [NeZero n]

def g (κ : ℝ) (x : Finset (Mom n)) :=
  exp (κ * (∑ i, ∑ j ∈ (Spin.square n).adj i, Spin.spin x i * Spin.spin x j) / 4)

def transfer (n : ℕ) [NeZero n] (κ : ℝ) : Matrix (Finset (Mom n)) (Finset (Mom n)) ℝ :=
  Matrix.of fun x y => g κ x / g κ y * Mat n κ 0 x y

theorem transfer_symm (κ : ℝ) : (transfer n κ).transpose = transfer n κ := by
  ext x y
  simp only [Matrix.transpose_apply,transfer,Matrix.of_apply,g,Mat,Spin.step,←exp_sub,←exp_add]
  have he : (∑ i, Spin.spin y i * Spin.spin x i) = ∑ i, Spin.spin x i * Spin.spin y i :=
    sum_congr rfl fun i _ => mul_comm _ _
  rw [he]
  congr 1
  ring

theorem transfer_power (κ : ℝ) (t : ℕ) (x y : Finset (Mom n)) :
    (transfer n κ ^ t) x y = (transfer n κ ^ t) y x := by
  have he : (transfer n κ ^ t).transpose = transfer n κ ^ t := by
    rw [Matrix.transpose_pow,transfer_symm]
  exact congrArg (fun A => A y x) he

theorem converted (κ : ℝ) (t : ℕ) (x y : Finset (Mom n)) :
    (transfer n κ ^ t) x y = g κ x / g κ y * Spin.strip (Mat n κ 0) t x y := by
  have hp (z : Finset (Mom n)) : 0 < g κ z := exp_pos _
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
    have h := hp z
    have h' := hp y
    field_simp

theorem transfer_pair (κ : ℝ) (t : ℕ) (x y : Finset (Mom n)) :
    Spin.strip (Mat n κ 0) t x y * Spin.strip (Mat n κ 0) t y x = ((transfer n κ ^ t) x y)^2 := by
  rw [sq,transfer_power κ t x y]
  conv_rhs => lhs; rw [transfer_power κ t y x]
  rw [converted,converted]
  have hx : 0 < g κ x := exp_pos _
  have hy : 0 < g κ y := exp_pos _
  field_simp

theorem transfer_trace (κ : ℝ) (j : ℕ) :
    Matrix.trace (transfer n κ ^ j) = shiftedZ κ 0 j (0 : Mom n) := by
  rw [unshifted,Spin.periodicZ,Matrix.trace]
  apply sum_congr rfl
  intro x _
  have hx : 0 < g κ x := exp_pos _
  rw [Matrix.diag_apply,converted,div_self hx.ne',one_mul]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.transfer_pair
#print axioms FieldParity.Local.Zero.transfer_trace

