import CloseJoint

/-! A single separation distance for two large sets can lose a
volume factor. Sum point-pair bounds at their own distances, while
retaining the same bound under arbitrary previous deletions. -/
noncomputable section
namespace FieldGlue.Close
open Finset Real IsingWind.Flat IsingCyclic
open scoped Classical

variable {X : Type} [DecidableEq X] {f : Finset X → ℝ}

theorem mixed_swap (S A B : Finset X) :
    mixed f S A B = mixed f S B A := by
  unfold mixed
  rw [show S ∪ A ∪ B = S ∪ B ∪ A by ext; simp [or_comm]]
  ring

theorem mixed_sum (S A B : Finset X) (g : X → ℝ)
    (h : ∀ u ∈ A, ∀ U, |mixed f U {u} B| ≤ g u) :
    |mixed f S A B| ≤ ∑ u ∈ A, g u := by
  induction A using Finset.induction_on with
  | empty => simp [mixed]
  | @insert u A hu ih =>
    have h₁ := h u (mem_insert_self _ _) (S ∪ A)
    have h₂ := ih (fun x hx => h x (mem_insert_of_mem hx))
    have he : mixed f S (insert u A) B = mixed f (S ∪ A) {u} B + mixed f S A B := by
      simp only [mixed,union_insert,union_singleton]
      ring
    rw [he,sum_insert hu]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

structure ProfileGap (h : ℝ) (A B : Finset Cubic) (δ : ℝ) where
  d : Cubic → Cubic → ℕ
  apart : ∀ u ∈ A, ∀ v ∈ B, Gap {u} {v} (d u v)
  small : (∑ u ∈ A, ∑ v ∈ B, pairCost h {u} {v} (d u v)) ≤ δ

variable {κ h δ : ℝ} {A B : Finset Cubic}

theorem ProfileGap.bound (P : ProfileGap h A B δ) (hk : 0 ≤ κ) (hp : 0 ≤ h)
    (S : Finset Cubic) : |mixed (F κ h) S A B| ≤ δ := by
  refine le_trans ?_ P.small
  apply mixed_sum
  intro u hu U
  rw [mixed_swap]
  apply mixed_sum
  intro v hv R
  rw [mixed_swap]
  obtain ⟨hl,hr⟩ := (P.apart u hu v hv).bulk hk hp R
  exact (abs_of_nonneg hl).trans_le hr

theorem ProfileGap.step (P : ProfileGap h A B (δ/2)) (hk : 0 ≤ κ) (hp : 0 ≤ h)
    (S : Finset Cubic) :
    2 * ((F κ h (S ∪ A ∪ B) - F κ h (S ∪ A)) -
      (F κ h (S ∪ B) - F κ h S)) ≤ δ := by
  have ht := (abs_le.mp (P.bound hk hp S)).2
  unfold mixed at ht
  linarith only [ht]

def ProfileGap.vertical (sep : ∀ u ∈ A, ∀ v ∈ B, u 0 + 2 ≤ v 0)
    (small : (∑ u ∈ A, ∑ v ∈ B, pairCost h {u} {v} (v 0 - u 0 - 2).toNat) ≤ δ) :
    ProfileGap h A B δ where
  d u v := (v 0 - u 0 - 2).toNat
  apart u hu v hv := Gap.axial (u 0) (by simp) (by
    intro y hy
    rw [mem_singleton] at hy
    have := sep u hu v hv
    subst y
    omega)
  small := small

end FieldGlue.Close
#print axioms FieldGlue.Close.mixed_swap
#print axioms FieldGlue.Close.mixed_sum
#print axioms FieldGlue.Close.ProfileGap.bound
#print axioms FieldGlue.Close.ProfileGap.step
#print axioms FieldGlue.Close.ProfileGap.vertical

