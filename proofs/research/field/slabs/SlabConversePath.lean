import GlueStack
import TransferPath

/-! Two arbitrary spin insertions at opposite layers of an even periodic stack. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open FieldGlue.Box TransferBridge
open scoped Classical
variable {T : Type} [DecidableEq T] [Fintype T] {t : ℕ} [NeZero t]
variable (W : Finset T → Finset T → ℝ)

def part (s : Fin t → Finset T) (y : Finset T) :=
  ∏ i, W (s i) (if i+1 = 0 then y else s (i+1))

theorem part_sum (y : Finset T) (f : Finset T → ℝ) :
    (∑ s : Fin t → Finset T, f (s 0) * part W s y) =
      ∑ x, f x * Spin.strip W t x y := by
  cases t with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ t =>
    rw [cons_sum]
    apply sum_congr rfl
    intro x _
    rw [expand_transfer,mul_sum]
    apply sum_congr rfl
    intro s _
    rw [Fin.cons_zero,part]
    apply congrArg (f x * ·)
    apply prod_congr rfl
    intro i _
    induction i using Fin.lastCases with
    | last => simp
    | cast j =>
      have he : j.castSucc + 1 = j.succ := by
        ext
        rw [Fin.val_add_one_of_lt (Fin.castSucc_lt_last j)]
        rfl
      simp [he]

omit [Fintype T] [DecidableEq T] in
theorem part_product (s : Fin (t+t) → Finset T) :
    (∏ i, W (s i) (s (i+1))) =
    part W (fun i : Fin t => s (i.castAdd t)) (s (Fin.natAdd t (0:Fin t))) *
    part W (fun i : Fin t => s (Fin.natAdd t i)) (s ((0:Fin t).castAdd t)) := by
  rw [← Equiv.prod_comp (finSumFinEquiv (m:=t) (n:=t)),Fintype.prod_sum_type]
  apply congrArg₂ (· * ·)
  · apply prod_congr rfl
    intro i _
    change W (s (i.castAdd t)) (s (i.castAdd t + 1)) = _
    rw [nextL]
    split <;> simp_all
  apply prod_congr rfl
  intro i _
  change W (s (Fin.natAdd t i)) (s (Fin.natAdd t i + 1)) = _
  rw [nextR]
  split <;> simp_all

theorem half_cycle (f : Finset T → Finset T → ℝ) :
    (∑ s : Fin (t+t) → Finset T,
      f (s ((0:Fin t).castAdd t)) (s (Fin.natAdd t (0:Fin t))) *
      ∏ i, W (s i) (s (i+1))) =
    ∑ x, ∑ y, f x y * (Spin.strip W t x y * Spin.strip W t y x) := by
  let e : (Fin (t+t) → Finset T) ≃ (Fin t → Finset T) × (Fin t → Finset T) :=
    (finSumFinEquiv.symm.arrowCongr (Equiv.refl (Finset T))).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  let F := fun (s u : Fin t → Finset T) => f (s 0) (u 0) * (part W s (u 0) * part W u (s 0))
  trans ∑ s, ∑ u, F s u
  · trans ∑ z : (Fin t → Finset T) × (Fin t → Finset T), F z.1 z.2
    · apply Fintype.sum_equiv e
      intro s
      rw [part_product]
      rfl
    rw [Fintype.sum_prod_type]
  rw [sum_comm]
  trans ∑ u : Fin t → Finset T, ∑ x, f x (u 0) * part W u x * Spin.strip W t x (u 0)
  · apply sum_congr rfl
    intro u _
    rw [←part_sum W (u 0) (fun x => f x (u 0) * part W u x)]
    apply sum_congr rfl
    intro s _
    unfold F
    ring
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  trans ∑ (u : Fin t → Finset T), (f x (u 0) * Spin.strip W t x (u 0)) * part W u x
  · apply sum_congr rfl
    intro u _
    ring
  rw [part_sum W x (fun y => f x y * Spin.strip W t x y)]
  simp only [mul_assoc]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.part_sum
#print axioms FieldParity.Local.Zero.half_cycle

