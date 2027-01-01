import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Geometry of the face-centered period lattice for a cubic norm.
Strict triangle inequality is required only on nonparallel pairs. -/
noncomputable section
namespace IsingFace

structure Cubic where
  ξ : ℤ → ℤ → ℤ → ℝ
  pos : 0 < ξ 1 0 0
  swap : ∀ x y z, ξ x y z = ξ y x z
  flip : ∀ x y z, ξ x y z = ξ x z y
  abs : ∀ x y z, ξ x y z = ξ |x| |y| |z|
  scale : ∀ (t x y z : ℤ), ξ (t*x) (t*y) (t*z) = (|t|:ℤ) * ξ x y z
  tri : ∀ x y z a b c, ξ (x+a) (y+b) (z+c) ≤ ξ x y z + ξ a b c
  strict : ∀ x y z a b c, x*b ≠ y*a → ξ (x+a) (y+b) (z+c) < ξ x y z + ξ a b c

namespace Cubic
variable (f : Cubic)
def mass := f.ξ 1 0 0
def diag := f.ξ 1 1 0
def body := f.ξ 1 1 1

lemma twice (x y z : ℤ) : f.ξ (x+x) (y+y) (z+z) = 2 * f.ξ x y z := by
  simpa [two_mul] using f.scale 2 x y z

lemma reflect (x y z : ℤ) : f.ξ x (-y) z = f.ξ x y z := by
  rw [f.abs x (-y) z, f.abs x y z, abs_neg]

lemma project (x y z : ℤ) : f.ξ x 0 z ≤ f.ξ x y z := by
  have h := f.tri x y z x (-y) z
  rw [f.reflect,add_neg_cancel] at h
  have h' := f.twice x 0 z
  rw [zero_add] at h'
  linarith

lemma project_strict (x y z : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) : f.ξ x 0 z < f.ξ x y z := by
  have h := f.strict x y z x (-y) z (by
    rw [mul_neg,mul_comm y]
    have h0 := mul_ne_zero hx hy
    omega)
  rw [f.reflect,add_neg_cancel] at h
  have h' := f.twice x 0 z
  rw [zero_add] at h'
  linarith

theorem gaps : f.mass < f.diag ∧ f.diag < 2*f.mass ∧ f.diag < f.body := by
  unfold mass diag body
  have h := f.strict 1 0 0 0 1 0 (by decide)
  rw [f.swap 0 1 0] at h
  norm_num at h
  refine ⟨f.project_strict _ _ _ (by decide) (by decide),by linarith,?_⟩
  rw [f.flip 1 1 0]
  exact f.project_strict _ _ _ (by decide) (by decide)

lemma coord (x y z : ℤ) : (|x|:ℤ) * f.mass ≤ f.ξ x y z := by
  have e : f.ξ x 0 0 = (|x|:ℤ) * f.mass := by simpa [mass] using f.scale x 1 0 0
  rw [← e]
  apply le_trans _ (f.project x y z)
  rw [f.flip x 0 z]
  exact f.project x z 0

lemma long {x : ℤ} (hx : 2 ≤ |x|) (y z : ℤ) : 2 * f.mass ≤ f.ξ x y z := by
  apply le_trans _ (f.coord x y z)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx) f.pos.le


def face (x y z : ℤ) : Prop :=
  (|x| = 1 ∧ |y| = 1 ∧ |z| = 0) ∨ (|x| = 1 ∧ |y| = 0 ∧ |z| = 1) ∨
  (|x| = 0 ∧ |y| = 1 ∧ |z| = 1)

theorem face_value {x y z : ℤ} (h : face x y z) : f.ξ x y z = f.diag := by
  rw [f.abs]
  rcases h with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · rw [a,b,c]; rfl
  · rw [a,b,c,f.flip]; rfl
  · rw [a,b,c,f.swap,f.flip]; rfl

/-- All other nonzero even periods cost at least twice the mass. -/
theorem other {x y z : ℤ} (he : 2 ∣ x+y+z) (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hf : ¬face x y z) : 2 * f.mass ≤ f.ξ x y z := by
  by_cases hx : 2 ≤ |x|
  · exact f.long hx y z
  by_cases hy : 2 ≤ |y|
  · rw [f.swap]; exact f.long hy x z
  by_cases hz : 2 ≤ |z|
  · rw [f.flip, f.swap]; exact f.long hz x y
  unfold face at hf
  have aux (u : ℤ) (h : ¬ 2 ≤ |u|) : -1 ≤ u ∧ u ≤ 1 := by
    have ht : |u| ≤ 1 := by omega
    exact abs_le.mp ht
  have unit (u : ℤ) (h : ¬ 2 ≤ |u|) : u = 0 ∧ |u| = 0 ∨
      (u = -1 ∨ u = 1) ∧ |u| = 1 := by
    have h' := aux u h
    rcases (show u = 0 ∨ u = -1 ∨ u = 1 by omega) with rfl | rfl | rfl <;> decide
  have ux := unit x hx
  have uy := unit y hy
  have uz := unit z hz
  omega

theorem minimum {x y z : ℤ} (he : 2 ∣ x+y+z) (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    f.diag ≤ f.ξ x y z ∧ (f.ξ x y z = f.diag ↔ face x y z) := by
  by_cases h : face x y z
  · exact ⟨(f.face_value h).ge,fun _ => h,f.face_value⟩
  have hlt := f.gaps.2.1.trans_le (f.other he hn h)
  exact ⟨hlt.le,fun e => (hlt.ne' e).elim, f.face_value⟩

end Cubic
end IsingFace
#print axioms IsingFace.Cubic.twice
#print axioms IsingFace.Cubic.reflect
#print axioms IsingFace.Cubic.project
#print axioms IsingFace.Cubic.project_strict
#print axioms IsingFace.Cubic.gaps
#print axioms IsingFace.Cubic.coord
#print axioms IsingFace.Cubic.long
#print axioms IsingFace.Cubic.face_value
#print axioms IsingFace.Cubic.other
#print axioms IsingFace.Cubic.minimum

