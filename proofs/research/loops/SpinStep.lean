import SpinNorm
import Mathlib.Tactic.LinearCombination

open Finset
noncomputable section
namespace Spin

/-! # A single-site perturbation of the full conditional moment vector

The vector contains one entry for each subset of all free sites. Bounds
are relative to cost A = 4 ^ A.card, even on the interior of the slab. -/

variable {T V : Type} [DecidableEq T] [Fintype T] [DecidableEq V]

def localBit (g : V → Fn T) := ∀ i, g i = 0 ∨ ∃ t, g i = hit {t}

omit [Fintype T] [DecidableEq V] in
theorem bit_pos {g : V → Fn T} (hg : localBit g) (i : V) (x : Finset T) : 0 ≤ g i x := by
  rcases hg i with h|⟨t,h⟩
  · simp [h]
  · rw [h]
    unfold hit
    split <;> norm_num

omit [DecidableEq V] in
theorem bit_mul {g : V → Fn T} (hg : localBit g) (i : V) (f : Fn T) :
    size (g i * f) ≤ 4*size f := by
  rcases hg i with h|⟨t,h⟩
  · rw [h, zero_mul, size_zero]
    exact mul_nonneg (by norm_num) (size_nonneg _)
  · rw [h]
    exact size_mul_bit _ _

def bump (u : ℝ) := (1 + 4*u)^6 - 1
def small (a b u : ℝ) := a + b * bump u + 4*(b*u)*(1+bump u)

theorem bump_pos {u : ℝ} (hu : 0 ≤ u) : 0 ≤ bump u :=
  sub_nonneg.mpr (one_le_pow₀ (by linarith))

theorem small_pos {a b u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) :
    0 ≤ small a b u := by
  have ht := bump_pos hu
  unfold small
  positivity

def remSets (G : Net V) (i : V) := (G.adj i).powerset.erase ∅

theorem rem_budget (G : Net V) (i : V) {u : ℝ} (hu : 0 ≤ u) :
    (∑ B ∈ remSets G i, u^B.card * cost B) ≤ bump u := by
  have hh : (1+4*u) ^ (G.adj i).card =
      ∑ B ∈ (G.adj i).powerset, u^B.card * cost B := by
    rw [← prod_const, prod_one_add]
    exact sum_congr rfl fun B _ => by rw [prod_const, mul_pow, mul_comm]; rfl
  rw [← sum_erase_add _ _ (mem_powerset.mpr (empty_subset (G.adj i)))] at hh
  have hc : cost (∅ : Finset V) = 1 := by simp [cost]
  rw [hc, card_empty, pow_zero, one_mul] at hh
  unfold bump remSets
  linarith [pow_le_pow_right₀ (show 1 ≤ 1 + 4*u by linarith) (G.degree i)]

abbrev Rows (V T : Type) := Finset V → Fn T

def diff (i : V) (F : Rows V T) (A : Finset V) := F A - F (insert i A)
def extra (G : Net V) (u : ℝ) (i : V) (F : Rows V T) (A : Finset V) :=
  ∑ B ∈ remSets G i, u^B.card • diff i F (A ∪ B)

def src (G : Net V) (g : V → Fn T) (a b u : ℝ) (i : V)
    (F : Rows V T) (A : Finset V) :=
  a • diff i F A + b • extra G u i F A +
    (b*u) • (g i * (diff i F A + extra G u i F A))

omit [Fintype T] [DecidableEq T] in
theorem src_sub (G : Net V) (g : V → Fn T) (a b u : ℝ) (i : V)
    (F J : Rows V T) (A : Finset V) :
    src G g a b u i (F-J) A = src G g a b u i F A - src G g a b u i J A := by
  have h (D : Finset V) : diff i (F-J) D = diff i F D - diff i J D := by
    funext x
    simp only [diff, Pi.sub_apply]
    ring
  have ht : extra G u i (F-J) A = extra G u i F A - extra G u i J A := by
    simp only [extra, h, smul_sub, sum_sub_distrib]
  unfold src
  rw [h, ht]
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  ring

theorem diff_bound {F : Rows V T} {M : ℝ} (hm : 0 ≤ M) (i : V) (A : Finset V)
    (ha : size (F A) ≤ M * cost A)
    (hb : size (F (insert i A)) ≤ M * cost (insert i A)) :
    size (diff i F A) ≤ 5*M*cost A := by
  refine (size_sub _ _).trans ?_
  linarith [mul_le_mul_of_nonneg_left (cost_insert_le A i) hm]

theorem extra_bound {F : Rows V T} {M u : ℝ} (hm : 0 ≤ M) (hu : 0 ≤ u)
    (G : Net V) (i : V) (A : Finset V)
    (h : ∀ D, D ≠ ∅ → size (F D) ≤ M * cost D) :
    size (extra G u i F A) ≤ 5*M*cost A*bump u := by
  unfold extra
  refine (size_sum _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rem_budget G i hu)
    (show 0 ≤ 5*M*cost A from mul_nonneg (by positivity) (cost_pos _).le))
  rw [mul_sum]
  refine sum_le_sum fun B hb => ?_
  have hne : A ∪ B ≠ ∅ := by
    intro hh
    exact (mem_erase.mp hb).1 (union_eq_empty.mp hh).2
  rw [size_smul, abs_of_nonneg (pow_nonneg hu _)]
  have he := diff_bound hm i (A ∪ B) (h _ hne) (h _ (insert_ne_empty _ _))
  calc
    _ ≤ u^B.card * (5*M*(cost A * cost B)) := mul_le_mul_of_nonneg_left
      (he.trans (mul_le_mul_of_nonneg_left (cost_union _ _) (by positivity))) (by positivity)
    _ = _ := by ring

theorem src_bound {F : Rows V T} {M u a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (G : Net V) {g : V → Fn T} (hg : localBit g) (i : V) (A : Finset V)
    (hm : 0 ≤ M) (h : ∀ D, size (F D) ≤ M * cost D) :
    size (src G g a b u i F A) ≤ 5 * small a b u * M * cost A := by
  have hd := diff_bound hm i A (h A) (h _)
  have he := extra_bound hm hu G i A fun D _ => h D
  have hf := (size_add _ _).trans (add_le_add hd he)
  have ht := (bit_mul hg i _).trans (mul_le_mul_of_nonneg_left hf (by norm_num))
  unfold src
  refine (size_add _ _).trans ((add_le_add_left (size_add _ _) _).trans ?_)
  rw [size_smul, size_smul, size_smul, abs_of_nonneg ha, abs_of_nonneg hb,
    abs_of_nonneg (mul_nonneg hb hu)]
  unfold small
  linarith only [mul_le_mul_of_nonneg_left hd ha, mul_le_mul_of_nonneg_left he hb,
    mul_le_mul_of_nonneg_left ht (mul_nonneg hb hu)]

variable [Fintype V]

omit [Fintype T] [DecidableEq T] in
/-- The exact recursion is valid for every real reference parameter p. -/
theorem recurrence (G : Net V) (g : V → Fn T) (u z p : ℝ) (i : V)
    (A : Finset V) (hi : i ∉ A) :
    moment G g u z (insert i A) = p • moment G g u z A +
      src G g ((1-p)*z-p) ((1-p)*z) u i (moment G g u z) A := by
  funext x
  have h := local_eq G g u z i A hi x
  rw [← sum_erase_add _ _ (mem_powerset.mpr (empty_subset (G.adj i))),
    card_empty, pow_zero, one_mul, union_empty] at h
  simp only [src, extra, diff, remSets, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.mul_apply, smul_eq_mul, Finset.sum_apply]
  linear_combination (1-p)*h

end Spin

#print axioms Spin.bit_pos
#print axioms Spin.bit_mul
#print axioms Spin.bump_pos
#print axioms Spin.small_pos
#print axioms Spin.rem_budget
#print axioms Spin.src_sub
#print axioms Spin.diff_bound
#print axioms Spin.extra_bound
#print axioms Spin.src_bound
#print axioms Spin.recurrence
