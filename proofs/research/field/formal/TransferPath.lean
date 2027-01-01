import SpinTrace
import Mathlib.Data.Fin.Tuple.Basic

/-! Expanding the periodic transfer trace into ordered layer configurations. -/
open Finset Spin
noncomputable section
namespace TransferBridge
variable {T : Type} [DecidableEq T] [Fintype T]
  (W : Finset T → Finset T → ℝ)

theorem cons_sum {A : Type} [Fintype A] {n : ℕ} (f : (Fin (n+1) → A) → ℝ) :
    ∑ s, f s = ∑ a, ∑ s : Fin n → A, f (Fin.cons a s) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).sum_comp f,Fintype.sum_prod_type]
  rfl

theorem expand_transfer (n : ℕ) (X Y : Finset T) :
    strip W (n+1) X Y = ∑ s : Fin n → Finset T,
      ∏ i : Fin (n+1), W (Fin.cons (α:=fun _ => Finset T) X s i) (Fin.snoc (α:=fun _ => Finset T) s Y i) := by
  induction n generalizing X with
  | zero =>
    simp [strip]
    rw [show (0 : Fin 1) = Fin.last 0 from rfl,Fin.snoc_last]
  | succ n ih =>
    rw [strip,cons_sum]
    refine sum_congr rfl fun Z _ => ?_
    rw [ih, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    conv_rhs => rw [Fin.prod_univ_succ]
    rw [← Fin.cons_snoc_eq_snoc_cons]
    simp only [Fin.cons_zero,Fin.cons_succ]

theorem wrap {A : Type} {n : ℕ} (X : A) (s : Fin n → A) (i : Fin (n+1)) :
    Fin.cons (α:=fun _ => A) X s (i+1) = Fin.snoc (α:=fun _ => A) s X i := by
  induction i using Fin.lastCases with
  | last => simp
  | cast j =>
    have he : j.castSucc + 1 = j.succ := by
      ext
      rw [Fin.val_add_one_of_lt (Fin.castSucc_lt_last j)]
      rfl
    rw [he,Fin.cons_succ,Fin.snoc_castSucc]

theorem cyclic (n : ℕ) [NeZero n] :
    periodicZ W n = ∑ s : Fin n → Finset T, ∏ i, W (s i) (s (i+1)) := by
  cases n with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ n =>
    rw [periodicZ,cons_sum]
    refine sum_congr rfl fun X _ => ?_
    rw [expand_transfer]
    simp only [wrap]
end TransferBridge
#print axioms TransferBridge.expand_transfer
#print axioms TransferBridge.cyclic
