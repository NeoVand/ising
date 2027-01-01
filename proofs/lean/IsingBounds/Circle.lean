import IsingBounds.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# The finite ferromagnetic Lee–Yang disk theorem

Write a configuration as its set of down spins. With the all-up weight
removed, inserting a bond of coupling K multiplies a configuration's weight
by exp(-2K) if the bond crosses the set, and by one otherwise. We allow any
real multiplier in [0,1], so the result also covers locked spins.

The proof preserves nonvanishing in the open polydisk one bond at a time.
For the two free variables we use the idea of Li, Li, Qi and Sun, §5.1.
Pairing an interior point with its negative avoids any boundary assumptions.
-/

noncomputable section
open Finset
open Complex (normSq)

namespace IsingBounds

variable {N : ℕ}

/-- Insert one edge with disagreement weight `c`. -/
def edgeCoeff (a : Finset (Fin N) → ℝ) (i j : Fin N) (c : ℝ)
    (S : Finset (Fin N)) : ℝ :=
  a S * (if (i ∈ S ↔ j ∈ S) then 1 else c)

/-- Normalized weights of a finite ferromagnet obtained by successive
edge insertions, starting from independent spins. -/
inductive Ferro {N : ℕ} : (Finset (Fin N) → ℝ) → Prop where
  | base : Ferro (fun _ => 1)
  | edge {a : Finset (Fin N) → ℝ} (ha : Ferro a) (i j : Fin N)
      (hij : i ≠ j) (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) :
      Ferro (edgeCoeff a i j c)

namespace Ferro
variable {a : Finset (Fin N) → ℝ}

theorem nonneg (ha : Ferro a) (S : Finset (Fin N)) : 0 ≤ a S := by
  induction ha with
  | base => exact zero_le_one
  | edge _ i j _ c hc _ ih =>
    unfold edgeCoeff
    exact mul_nonneg ih (by split; exact zero_le_one; exact hc)

theorem empty (ha : Ferro a) : a ∅ = 1 := by
  induction ha with
  | base => rfl
  | edge _ _ _ _ _ _ _ ih => simp [edgeCoeff, ih]

theorem compl (ha : Ferro a) (S : Finset (Fin N)) : a Sᶜ = a S := by
  induction ha with
  | base => rfl
  | edge _ i j _ _ _ _ ih =>
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [edgeCoeff, ih, hi, hj]

theorem univ (ha : Ferro a) : a Finset.univ = 1 := by
  simpa [ha.empty] using ha.compl ∅

end Ferro

/-! ## The two-site step -/

private lemma disk_linear_bound (u v : ℂ)
    (h : ∀ y : ℂ, ‖y‖ < 1 → u + v*y ≠ 0) : normSq v ≤ normSq u := by
  have hle : ‖v‖ ≤ ‖u‖ := by
    by_contra! hlt
    have hv := (norm_nonneg u).trans_lt hlt
    have hv' := norm_pos_iff.mp hv
    apply h (-u / v)
    · rw [norm_div, norm_neg, div_lt_one hv]
      exact hlt
    · field_simp
      ring
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg v) hle 2

private lemma disk_linear_nonzero (u v : ℂ) (hu : u ≠ 0)
    (h : normSq v ≤ normSq u) (y : ℂ) (hy : ‖y‖ < 1) : u + v*y ≠ 0 := by
  have hy' : normSq y < 1 := by
    rw [Complex.normSq_eq_norm_sq, sq_lt_one_iff_abs_lt_one, abs_of_nonneg (norm_nonneg y)]
    exact hy
  intro heq
  have hlt : normSq (v*y) < normSq u := by
    rw [Complex.normSq_mul]
    exact (mul_le_mul_of_nonneg_right h (Complex.normSq_nonneg y)).trans_lt
      (mul_lt_of_lt_one_right (Complex.normSq_pos.mpr hu) hy')
  have heq' := congrArg normSq (eq_neg_of_add_eq_zero_left heq)
  rw [Complex.normSq_neg] at heq'
  exact hlt.ne heq'.symm

/-- Pair the points x and -x so the mixed terms cancel. -/
private lemma disk_pair (A B C D : ℂ)
    (h : ∀ x : ℂ, ‖x‖ < 1 → normSq (C + D*x) ≤ normSq (A + B*x))
    (x : ℂ) (hx : ‖x‖ < 1) :
    normSq C + normSq D * normSq x ≤ normSq A + normSq B * normSq x := by
  have hp := h x hx
  have hm := h (-x) (by rwa [norm_neg])
  simp only [mul_neg, ← sub_eq_add_neg, Complex.normSq_sub, Complex.normSq_add,
    Complex.normSq_mul] at hp hm
  linarith only [hp, hm]

private lemma disk_mix (A B C D : ℂ) (c : ℝ) :
    normSq (A + c*B) - normSq (c*C + D) =
      c * (normSq (A + B) - normSq (C + D)) +
      (1-c) * ((normSq A - normSq D) + c * (normSq C - normSq B)) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Attenuating the single-site terms by the same factor in [0,1]
preserves nonvanishing for two free fugacities in the open disk. -/
theorem disk_two_site (A B C D : ℂ)
    (h : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → (A + B*x) + (C + D*x)*y ≠ 0)
    (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (x y : ℂ) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    (A + c*(B*x)) + (c*C + D*x)*y ≠ 0 := by
  have hb : ∀ z : ℂ, ‖z‖ < 1 → normSq (C + D*z) ≤ normSq (A + B*z) :=
    fun z hz => disk_linear_bound _ _ (fun u hu => h z u hz hu)
  have hcB : ∀ z : ℂ, ‖z‖ < 1 → normSq (B + D*z) ≤ normSq (A + C*z) := by
    intro z hz
    refine disk_linear_bound _ _ fun u hu => ?_
    rw [show (A + C*z) + (B + D*z)*u = (A + B*u) + (C + D*u)*z by ring]
    exact h u z hu hz
  have hcx : ‖(c : ℂ) * x‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
    exact (mul_le_of_le_one_left (norm_nonneg x) hc').trans_lt hx
  apply disk_linear_nonzero _ _ _ _ y hy
  · rw [mul_left_comm (c : ℂ) B x]
    simpa using h ((c : ℂ) * x) 0 hcx (by simp)
  · have hx' : 0 ≤ 1 - normSq x := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg x]
    have hab := disk_pair A B C D hb x hx
    have hac := disk_pair A C B D hcB x hx
    have hBx := mul_nonneg (Complex.normSq_nonneg B) hx'
    have hCx := mul_nonneg (Complex.normSq_nonneg C) hx'
    have h₀ : 0 ≤ normSq A - normSq (D*x) := by
      rw [Complex.normSq_mul]
      linarith only [hab, hac, hBx, hCx]
    have h₁ : 0 ≤ normSq A - normSq (D*x) + (normSq C - normSq (B*x)) := by
      rw [Complex.normSq_mul, Complex.normSq_mul]
      linarith only [hac, hBx, hCx]
    have hrem : 0 ≤ normSq A - normSq (D*x) + c * (normSq C - normSq (B*x)) := by
      linarith only [mul_nonneg (sub_nonneg.mpr hc') h₀, mul_nonneg hc h₁]
    apply sub_nonneg.mp
    rw [disk_mix]
    exact add_nonneg (mul_nonneg hc (sub_nonneg.mpr (hb x hx)))
      (mul_nonneg (sub_nonneg.mpr hc') hrem)

/-! ## From two sites to a finite graph -/

/-- The normalized partition function with one fugacity per spin. -/
def multiQ (a : Finset (Fin N) → ℝ) (z : Fin N → ℂ) : ℂ :=
  ∑ S : Finset (Fin N), (a S : ℂ) * ∏ k ∈ S, z k

private def pins (z : Fin N → ℂ) (i j : Fin N) (x y : ℂ) (k : Fin N) : ℂ :=
  if k = i then x else if k = j then y else z k

private lemma pins_prod (z : Fin N → ℂ) (i j : Fin N) (hij : i ≠ j)
    (x y : ℂ) (S : Finset (Fin N)) :
    (∏ k ∈ S, pins z i j x y k) =
    (∏ k ∈ S, pins z i j 1 1 k) * (if i ∈ S then x else 1) *
      (if j ∈ S then y else 1) := by
  have heq (k : Fin N) : pins z i j x y k =
      pins z i j 1 1 k * (if k = i then x else 1) * (if k = j then y else 1) := by
    by_cases hi : k = i
    · subst k
      simp [pins, hij]
    · by_cases hj : k = j <;> simp [pins, hi, hj, hij.symm]
  simp_rw [heq]
  rw [prod_mul_distrib, prod_mul_distrib, prod_ite_eq' S i (fun _ => x),
    prod_ite_eq' S j (fun _ => y)]

/-- Group the monomials by which of the two endpoints they contain.
The coefficients A, B, C, D do not depend on the new edge weight. -/
private lemma split_sites (a : Finset (Fin N) → ℝ) (z : Fin N → ℂ)
    (i j : Fin N) (hij : i ≠ j) :
    ∃ A B C D : ℂ, ∀ (c : ℝ) (x y : ℂ),
      multiQ (edgeCoeff a i j c) (pins z i j x y) =
      (A + c*(B*x)) + (c*C + D*x)*y := by
  let w (S : Finset (Fin N)) := (a S : ℂ) * ∏ k ∈ S, pins z i j 1 1 k
  let A := ∑ S : Finset (Fin N), if i ∉ S ∧ j ∉ S then w S else 0
  let B := ∑ S : Finset (Fin N), if i ∈ S ∧ j ∉ S then w S else 0
  let C := ∑ S : Finset (Fin N), if i ∉ S ∧ j ∈ S then w S else 0
  let D := ∑ S : Finset (Fin N), if i ∈ S ∧ j ∈ S then w S else 0
  refine ⟨A, B, C, D, ?_⟩
  intro c x y
  simp only [multiQ, A, B, C, D, sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [pins_prod z i j hij]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [edgeCoeff, hi, hj, w] <;> ring

/-- Lee–Yang nonvanishing in the whole open polydisk. -/
theorem Ferro.polydisk {a : Finset (Fin N) → ℝ} (ha : Ferro a) :
    ∀ z : Fin N → ℂ, (∀ i, ‖z i‖ < 1) → multiQ a z ≠ 0 := by
  induction ha with
  | base =>
    intro z hz
    have heq : multiQ (fun _ => 1) z = ∏ i, (1 + z i) := by
      simp only [multiQ, prod_one_add, powerset_univ, Complex.ofReal_one, one_mul]
    rw [heq, prod_ne_zero_iff]
    intro i _ hi
    have hz' := hz i
    have hneg : z i = -1 := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hi)
    rw [hneg, norm_neg, norm_one] at hz'
    exact (lt_irrefl _) hz'
  | @edge a _ i j hij c hc hc' ih =>
    intro z hz
    obtain ⟨A, B, C, D, hsplit⟩ := split_sites a z i j hij
    have horig : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 →
        (A + B*x) + (C + D*x)*y ≠ 0 := by
      intro x y hx hy
      have horig := hsplit 1 x y
      have hunit : edgeCoeff a i j 1 = a := by funext S; simp [edgeCoeff]
      simp only [hunit, Complex.ofReal_one, one_mul] at horig
      rw [← horig]
      apply ih
      intro k
      unfold pins
      split
      · exact hx
      · split
        · exact hy
        · exact hz k
    have hpin : pins z i j (z i) (z j) = z := by
      funext k
      by_cases hi : k = i <;> by_cases hj : k = j <;> simp [pins, hi, hj, hij.symm]
    have heq := hsplit c (z i) (z j)
    rw [hpin] at heq
    rw [heq]
    exact disk_two_site A B C D horig c hc hc' (z i) (z j) (hz i) (hz j)

/-- Specialization to a uniform fugacity. -/
theorem Ferro.disk {a : Finset (Fin N) → ℝ} (ha : Ferro a) {t : ℂ} (ht : ‖t‖ < 1) :
    ∑ S : Finset (Fin N), (a S : ℂ) * t ^ S.card ≠ 0 := by
  simpa only [multiQ, prod_const] using ha.polydisk (fun _ => t) (fun _ => ht)

end IsingBounds
