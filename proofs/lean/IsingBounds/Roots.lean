import IsingBounds.Spectrum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Algebra.BigOperators.Fin

/-!
# From zero-freeness in the open disk to the normalized Lee–Yang spectrum

Complement symmetry gives a monic self-reciprocal polynomial. Hence every
root lies on the unit circle. Taking the squared norm of its linear factors
produces the real factorization in `Box.circle`, with multiplicities retained.
-/

noncomputable section
open Polynomial Finset
namespace IsingBounds

variable {N : ℕ}

/-- Polynomial of the down-spin activities, in the complex fugacity variable. -/
def partitionPoly (a : Finset (Fin N) → ℝ) : ℂ[X] :=
  ∑ S : Finset (Fin N), C (a S : ℂ) * X ^ S.card

theorem partitionPoly_eval (a : Finset (Fin N) → ℝ) (z : ℂ) :
    (partitionPoly a).eval z = ∑ S : Finset (Fin N), (a S : ℂ) * z ^ S.card := by
  simp [partitionPoly, Polynomial.eval_finsetSum]

theorem partitionPoly_real (a : Finset (Fin N) → ℝ) (t : ℝ) :
    (partitionPoly a).eval (t : ℂ) = (partition a t : ℂ) := by
  simp [partitionPoly_eval, partition]

private lemma poly_card_bound (S : Finset (Fin N)) : S.card ≤ N := by
  simpa using S.card_le_univ

theorem partitionPoly_monic (a : Finset (Fin N) → ℝ) (ha : a ∅ = 1)
    (hsym : ∀ S, a Sᶜ = a S) :
    (partitionPoly a).Monic ∧ (partitionPoly a).natDegree = N := by
  have htop : a univ = 1 := by simpa [ha] using hsym ∅
  have hc : (partitionPoly a).coeff N = 1 := by
    rw [partitionPoly, finsetSum_coeff, Finset.sum_eq_single (univ : Finset (Fin N))]
    · simp [htop]
    · intro S _ hs
      have hne : N ≠ S.card := fun e => hs (S.eq_univ_of_card (by simpa using e.symm))
      rw [coeff_C_mul_X_pow, ite_eq_right hne]
    · simp
  have hd : (partitionPoly a).natDegree ≤ N := by
    apply natDegree_sum_le_of_forall_le
    intro S _
    exact (natDegree_C_mul_X_pow_le _ _).trans (poly_card_bound S)
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one N hd hc,
    natDegree_eq_of_le_of_coeff_ne_zero hd (by rw [hc]; norm_num)⟩

theorem partitionPoly_reciprocal (a : Finset (Fin N) → ℝ)
    (hsym : ∀ S, a Sᶜ = a S) {z : ℂ} (hz : z ≠ 0) :
    z ^ N * (partitionPoly a).eval z⁻¹ = (partitionPoly a).eval z := by
  rw [partitionPoly_eval, partitionPoly_eval, Finset.mul_sum]
  refine Finset.sum_nbij' (fun S => Sᶜ) (fun S => Sᶜ)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (fun _ _ => compl_compl _) (fun _ _ => compl_compl _) ?_
  intro S _
  rw [hsym S, card_compl, Fintype.card_fin, pow_sub₀ z hz (poly_card_bound S), inv_pow]
  ring

theorem partitionPoly_root_norm (a : Finset (Fin N) → ℝ)
    (hsym : ∀ S, a Sᶜ = a S)
    (hdisk : ∀ z : ℂ, ‖z‖ < 1 → (∑ S : Finset (Fin N), (a S : ℂ) * z ^ S.card) ≠ 0)
    {z : ℂ} (hz : (partitionPoly a).IsRoot z) : ‖z‖ = 1 := by
  have he : (partitionPoly a).eval z = 0 := hz
  have hd (w : ℂ) (hw : ‖w‖ < 1) : (partitionPoly a).eval w ≠ 0 := by
    rw [partitionPoly_eval]
    exact hdisk w hw
  rcases lt_trichotomy ‖z‖ 1 with h | h | h
  · exact (hd z h he).elim
  · exact h
  · have nz : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h)
    have hinv : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
    have hne := mul_ne_zero (pow_ne_zero N nz) (hd z⁻¹ hinv)
    exact (hne ((partitionPoly_reciprocal a hsym nz).trans he)).elim

private theorem enumerate_roots (m : Multiset ℂ) (hc : m.card = N) :
    ∃ f : Fin N → ℂ, m = ↑(List.ofFn f) := by
  have h := m.length_toList.trans hc
  exact ⟨fun i => m.toList.get (Fin.cast h.symm i), by
    rw [← List.ofFn_congr h, List.ofFn_get, Multiset.coe_toList]⟩

private lemma root_normSq {z : ℂ} (hz : ‖z‖ = 1) (t : ℝ) :
    ‖(t:ℂ) - z‖^2 = 1 - 2*t*Real.cos z.arg + t^2 := by
  have hc := Complex.norm_mul_cos_arg z
  rw [hz, one_mul] at hc
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_ofReal, ← Complex.sq_norm z, hz, hc]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re]
  ring

/-- A monic spin-reversal symmetric polynomial that is zero-free in the open
disk admits the required angular factorization on the whole real line.
Nonnegativity of the activities is not needed for this algebraic implication. -/
theorem partitionPoly_circle (a : Finset (Fin N) → ℝ) (ha : a ∅ = 1)
    (hsym : ∀ S, a Sᶜ = a S)
    (hdisk : ∀ z : ℂ, ‖z‖ < 1 → (∑ S : Finset (Fin N), (a S : ℂ) * z ^ S.card) ≠ 0) :
    ∃ θ : Fin N → ℝ, ∀ t : ℝ, (partition a t)^2 =
      ∏ i, (1 - 2*t*Real.cos (θ i)+t^2) := by
  obtain ⟨hm, hd⟩ := partitionPoly_monic a ha hsym
  have hs := IsAlgClosed.splits (partitionPoly a)
  obtain ⟨z, hz⟩ := enumerate_roots (partitionPoly a).roots
    (hs.natDegree_eq_card_roots.symm.trans hd)
  have hnorm (i : Fin N) : ‖z i‖ = 1 := by
    apply partitionPoly_root_norm a hsym hdisk
    rw [← Polynomial.mem_roots hm.ne_zero, hz, Multiset.mem_coe, List.mem_ofFn]
    exact ⟨i, rfl⟩
  refine ⟨fun i => (z i).arg, ?_⟩
  intro t
  have hprod : (partition a t : ℂ) = ∏ i, ((t:ℂ) - z i) := by
    rw [← partitionPoly_real, hs.eval_eq_prod_roots_of_monic hm, hz,
      Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
    rfl
  calc
    (partition a t)^2 = ‖(partition a t : ℂ)‖^2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ = ∏ i, ‖(t:ℂ) - z i‖^2 := by rw [hprod, norm_prod, Finset.prod_pow]
    _ = _ := Finset.prod_congr rfl (fun i _ => root_normSq (hnorm i) t)

/-- Package a disk theorem and its nonnegative spin system as a finite spectrum. -/
def boxOfDisk (hN : 0 < N) (a : Finset (Fin N) → ℝ) (ha : a ∅ = 1)
    (hp : ∀ S, 0 ≤ a S) (hsym : ∀ S, a Sᶜ = a S)
    (hdisk : ∀ z : ℂ, ‖z‖ < 1 → (∑ S : Finset (Fin N), (a S : ℂ) * z ^ S.card) ≠ 0) :
    Box where
  size := N
  hsize := hN
  activity := a
  empty := ha
  positive := hp
  angle := (partitionPoly_circle a ha hsym hdisk).choose
  circle := (partitionPoly_circle a ha hsym hdisk).choose_spec

theorem exists_box (hN : 0 < N) (a : Finset (Fin N) → ℝ) (ha : a ∅ = 1)
    (hp : ∀ S, 0 ≤ a S) (hsym : ∀ S, a Sᶜ = a S)
    (hdisk : ∀ z : ℂ, ‖z‖ < 1 → (∑ S : Finset (Fin N), (a S : ℂ) * z ^ S.card) ≠ 0) :
    ∃ θ : Fin N → ℝ, ∀ t : ℝ, (partition a t)^2 =
      ∏ i, (1 - 2*t*Real.cos (θ i)+t^2) :=
  ⟨(boxOfDisk hN a ha hp hsym hdisk).angle, (boxOfDisk hN a ha hp hsym hdisk).circle⟩

end IsingBounds
