import CloseMixed
import CloseBulk

/-! Crossing and joint corrections in an infinite-volume deletion
logarithm. The cost is uniform over the background already deleted. -/
noncomputable section
namespace FieldGlue.Close
open Finset Real IsingCover FieldParity.Local IsingWind.Flat Filter Topology
open scoped Classical
variable {κ h : ℝ} {A B : Finset Cubic} {d : ℕ} {δ : ℝ}

def pairCost (h : ℝ) (A B : Finset Cubic) (d : ℕ) :=
  (incident B).card * ((incident A).card * cost h d)

structure Gap (A B : Finset Cubic) (d : ℕ) where
  p : Cubic → ℤ
  step : Lip p
  low : ∀ x ∈ A, p x ≤ 0
  high : ∀ x ∈ B, (d:ℤ)+2 ≤ p x

def Gap.axial (a : ℤ) (ha : ∀ x ∈ A, x 0 ≤ a) (hb : ∀ x ∈ B, a + d + 2 ≤ x 0) :
    Gap A B d where
  p x := x 0 - a
  step := by
    rintro u v ⟨j,rfl⟩
    simp only [TilePressure.axis,Pi.add_apply]
    split <;> omega
  low x hx := sub_nonpos.mpr (ha x hx)
  high x hx := by have := hb x hx; omega

theorem sub_union (A B Λ : Finset Cubic) :
    (A ∪ B).subtype (· ∈ Λ) = A.subtype (· ∈ Λ) ∪ B.subtype (· ∈ Λ) := by
  ext i; simp

theorem Gap.finite (H : Gap A B d) (hk : 0 ≤ κ) (hp : 0 ≤ h) (S Ω : Finset Cubic) :
    0 ≤ IsingCyclic.mixed (fun T => FAt κ h T Ω) S A B ∧
    IsingCyclic.mixed (fun T => FAt κ h T Ω) S A B ≤ pairCost h A B d := by
  let G := boxNet h (cubicK κ) Ω
  have hk' : ∀ i, 0 ≤ G.K i := fun _ => cubic_pos hk _ _
  have ha (u : Ω) (hu : u ∈ A.subtype (· ∈ Ω)) := H.low _ (mem_subtype.mp hu)
  have hb (u : Ω) (hu : u ∈ B.subtype (· ∈ Ω)) := H.high _ (mem_subtype.mp hu)
  obtain ⟨hl,hr⟩ := mixed_height hk' hp (fun _ => le_rfl) (S.subtype (· ∈ Ω))
    (lifted_height H.step Ω κ h) ha hb
  simp only [IsingCyclic.mixed,FAt,sub_union]
  refine ⟨hl,hr.trans ?_⟩
  have hm := cost_pos h d
  exact mul_le_mul (Nat.cast_le.mpr (touch_count κ h B Ω))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (touch_count κ h A Ω)) hm.le)
    (by positivity) (by positivity)

theorem Gap.bulk (H : Gap A B d) (hk : 0 ≤ κ) (hp : 0 ≤ h) (S : Finset Cubic) :
    0 ≤ IsingCyclic.mixed (F κ h) S A B ∧
    IsingCyclic.mixed (F κ h) S A B ≤ pairCost h A B d := by
  have ht := FAt_limit hk hp
  have hu := (((ht (S ∪ A ∪ B)).sub (ht (S ∪ A))).sub (ht (S ∪ B))).add (ht S)
  exact isClosed_Icc.mem_of_tendsto hu (Eventually.of_forall fun Ω => H.finite hk hp S Ω)

structure Far (h : ℝ) (A B : Finset Cubic) (δ : ℝ) where
  d : ℕ
  gap : Gap A B d
  small : pairCost h A B d ≤ δ

theorem Far.bound (H : Far h A B δ) (hk : 0 ≤ κ) (hp : 0 ≤ h) (S : Finset Cubic) :
    |IsingCyclic.mixed (F κ h) S A B| ≤ δ := by
  obtain ⟨hl,hr⟩ := H.gap.bulk hk hp S
  exact (abs_of_nonneg hl).trans_le (hr.trans H.small)

theorem Far.extra (H : Far h A B δ) (hk : 0 ≤ κ) (hp : 0 ≤ h) (S : Finset Cubic) :
    |(F κ h (S ∪ A ∪ B) - F κ h (S ∪ A)) -
      (F κ h (S ∪ B) - F κ h S)| ≤ δ := by
  rw [sub_sub_eq_add_sub,add_sub_right_comm]
  exact H.bound hk hp S

end FieldGlue.Close
#print axioms FieldGlue.Close.Gap.axial
#print axioms FieldGlue.Close.sub_union
#print axioms FieldGlue.Close.Gap.finite
#print axioms FieldGlue.Close.Gap.bulk
#print axioms FieldGlue.Close.Far.bound
#print axioms FieldGlue.Close.Far.extra

