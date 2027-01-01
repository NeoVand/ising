import ZeroBoundary

/-! Expand one field at a time. A toggled test set permits overlapping
sources, including a new field at the distinguished point itself. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real
open scoped Classical
variable {V E : Type} [DecidableEq V]

namespace FieldStep

theorem twice (z : V) (T : Finset V) : flip z (flip z T) = T := by
  by_cases h : z ∈ T
  · simp [flip,h]
  · simp [flip,h]

theorem swap (z y : V) (T : Finset V) : flip z (flip y T) = flip y (flip z T) := by
  by_cases h : z = y
  · rw [h]
  ext v
  by_cases hv : v = z
  · subst v
    simp [flip]; split_ifs <;> simp_all
  by_cases hv' : v = y
  · subst v
    simp [flip]; split_ifs <;> simp_all
  unfold flip
  split_ifs <;> simp [hv,hv']

def Bound (F : Finset V → ℝ) (k : V → ℝ) (b : ℝ) (x : V) :=
  ∀ S, F (flip x S) ≤ (∑ y ∈ S, F (flip y S) * k y) + b * F S

variable {F : Finset V → ℝ} {k : V → ℝ} {b d q : ℝ} {x : V}

theorem extra (hf : ∀ S, 0 ≤ F S) (hk : ∀ y, 0 ≤ k y) (z : V) (S : Finset V) :
    (∑ y ∈ flip z S, F (flip y (flip z S)) * k y) ≤
      (∑ y ∈ S, F (flip z (flip y S)) * k y) + F S * k z := by
  let g := fun y => F (flip z (flip y S)) * k y
  have hg (y : V) : 0 ≤ g y := mul_nonneg (hf _) (hk _)
  simp_rw [swap _ z S]
  change (∑ y ∈ flip z S, g y) ≤ (∑ y ∈ S, g y) + F S * k z
  rw [flip]
  split
  · exact le_add_of_le_of_nonneg (sum_le_sum_of_subset_of_nonneg
      (erase_subset _ _) (fun i _ _ => hg i)) (mul_nonneg (hf _) (hk z))
  · rename_i hz
    rw [Finset.sum_insert hz,add_comm]
    exact le_of_eq (by simp [g,twice])

theorem transfer (hf : ∀ S, 0 ≤ F S) (hk : ∀ y, 0 ≤ k y)
    (hd : 0 ≤ d) (hq : 0 ≤ q) (z : V) (H : Bound F k b x) :
    Bound (fun S => d * (F S + q * F (flip z S))) k (b + k z * q) x := by
  intro S
  dsimp only
  rw [swap z x]
  have h0 := H S
  have h1 := (H (flip z S)).trans (add_le_add (extra hf hk z S) le_rfl)
  apply (mul_le_mul_of_nonneg_left
    (add_le_add h0 (mul_le_mul_of_nonneg_left h1 hq)) hd).trans
  simp only [mul_assoc,add_mul,sum_add_distrib,← mul_sum]
  linarith only [show 0 ≤ d * q^2 * k z * F (flip z S) from
    mul_nonneg (mul_nonneg (mul_nonneg hd (sq_nonneg _)) (hk _)) (hf _)]

end FieldStep
end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.FieldStep.transfer
