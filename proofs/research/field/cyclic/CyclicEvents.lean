import CyclicRegular

/-! Replace a finite seam event by the expected count of regular rings.
Bad configurations and ordered pairs of regular rings are charged
separately. Only event parity at counts zero and one is required. -/
noncomputable section
namespace IsingCyclic
open Finset
open scoped Classical

theorem event_loss (occurs bad : Prop) (k : ℕ)
    (zero : ¬bad → k = 0 → ¬occurs) (one : ¬bad → k = 1 → occurs) :
    |(if occurs then (1:ℝ) else 0) - k| ≤
      (if bad then (1:ℝ) else 0) + (k:ℝ)*(k-1) := by
  rcases k with _ | _ | k
  · by_cases h : bad
    · split <;> simp
    · simp [h,zero h rfl]
  · by_cases h : bad
    · split <;> simp
    · simp [h,one h rfl]
  · push_cast
    rw [abs_le]
    split_ifs <;> constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) k]

variable {I : Type} [Fintype I] {t V : ℕ} {D a ε K ρ : ℝ} {G : I → Batch t}
variable (reg : ∀ i, Regular (G i) V D a ε K ρ)

def count {Ω : Type} (has : ∀ i, (reg i).R → Ω → Prop) (z : Ω) :=
  ∑ i, ∑ r, if has i r z then 1 else 0

structure Events (target bad pair : ℝ) where
  Ω : Type
  fin : Fintype Ω
  μ : Ω → ℝ
  nonneg : ∀ z, 0 ≤ μ z
  has : ∀ i, (reg i).R → Ω → Prop
  seam : Ω → Prop
  out : Ω → Prop
  zero : ∀ z, ¬out z → count reg has z = 0 → ¬seam z
  one : ∀ z, ¬out z → count reg has z = 1 → seam z
  value : target = ∑ z, μ z * (if seam z then 1 else 0)
  marginal : ∀ i r, (reg i).W r = ∑ z, μ z * (if has i r z then 1 else 0)
  rare : (∑ z, μ z * (if out z then 1 else 0)) ≤ bad
  two : (∑ z, μ z * ((count reg has z:ℝ) * ((count reg has z:ℝ)-1))) ≤ pair

attribute [instance] Events.fin
variable {reg} {target bad pair : ℝ}

theorem Events.expected (H : Events reg target bad pair) :
    ∑ i, (reg i).total = ∑ z, H.μ z * (count reg H.has z:ℝ) := by
  simp only [Regular.total,H.marginal,count,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero,mul_sum]
  rw [sum_comm (s := (univ : Finset H.Ω))]
  exact sum_congr rfl fun i _ => sum_comm

theorem Events.bound (H : Events reg target bad pair) :
    |target - ∑ i, (reg i).total| ≤ bad + pair := by
  have h := add_le_add H.rare H.two
  rw [← sum_add_distrib] at h
  rw [H.value,H.expected,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ h
  apply sum_le_sum
  intro z _
  rw [← mul_sub,← mul_add,abs_mul,abs_of_nonneg (H.nonneg z)]
  exact mul_le_mul_of_nonneg_left
    (event_loss _ _ _ (H.zero z) (H.one z)) (H.nonneg z)

end IsingCyclic
#print axioms IsingCyclic.event_loss
#print axioms IsingCyclic.Events.expected
#print axioms IsingCyclic.Events.bound

