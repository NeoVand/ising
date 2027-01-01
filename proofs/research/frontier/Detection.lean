import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
From local detection to absence of an extra branch, in a complex momentum sector.
The rank-one approximation is allowed to be non-Hermitian. The bound on two
rows must hold for every linear combination, not just for each row separately.
-/
open scoped InnerProductSpace
open Finset
noncomputable section
namespace IsingDetection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*}

def gram (I : Finset ι) (w : ι → ℝ) (v : ι → E) (x : E) : ℝ :=
  ∑ i ∈ I, w i * ‖⟪x,v i⟫_ℂ‖ ^ 2

theorem null_bound {I : Finset ι} {w : ι → ℝ} {v : ι → E}
    {ε : ℝ} {z : E} {L : E →ₗ[ℂ] ℂ}
    (h : ∀ x, |gram I w v x - (⟪x,L x • z⟫_ℂ).re| ≤ ε * ‖x‖^2)
    {x : E} (hx : L x = 0) : gram I w v x ≤ ε * ‖x‖^2 := by
  have he := h x
  rw [hx, zero_smul, inner_zero_right, Complex.zero_re, sub_zero] at he
  exact (le_abs_self _).trans he

theorem row_bound {I : Finset ι} {w : ι → ℝ} {v : ι → E} {i : ι} (hi : i ∈ I)
    (hw : ∀ k ∈ I, 0 ≤ w k) (x : E) :
    w i * ‖⟪x,v i⟫_ℂ‖^2 ≤ gram I w v x :=
  single_le_sum (f := fun k => w k * ‖⟪x,v k⟫_ℂ‖^2)
    (fun k hk => mul_nonneg (hw k hk) (sq_nonneg _)) hi

theorem gram_pair {I : Finset ι} {w : ι → ℝ} {v : ι → E} {i j : ι}
    (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)
    (hw : ∀ k ∈ I, 0 ≤ w k)
    {μ : ℝ} (h₁ : μ ≤ w i) (h₂ : μ ≤ w j) (x : E) :
    μ * (‖⟪x,v i⟫_ℂ‖^2 + ‖⟪x,v j⟫_ℂ‖^2) ≤ gram I w v x := by
  classical
  rw [mul_add]
  apply (add_le_add (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))
      (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))).trans
  unfold gram
  rw [← add_sum_erase _ _ hi]
  exact add_le_add le_rfl
    (row_bound (I := I.erase i) (mem_erase.mpr ⟨hne.symm,hj⟩)
      (fun k hk => hw k (mem_of_mem_erase hk)) x)

theorem pair_cauchy (x y : E) (a b : ℂ) :
    let t := a • x + b • y
    (‖t‖^2)^2 ≤ (‖a‖^2+‖b‖^2)*(‖⟪t,x⟫_ℂ‖^2+‖⟪t,y⟫_ℂ‖^2) := by
  intro t
  have h : ‖t‖^2 ≤ ‖a‖*‖⟪t,x⟫_ℂ‖+‖b‖*‖⟪t,y⟫_ℂ‖ := by
    have he : ⟪t,t⟫_ℂ = a*⟪t,x⟫_ℂ + b*⟪t,y⟫_ℂ := by
      exact (inner_add_right t (a • x) (b • y)).trans (by rw [inner_smul_right, inner_smul_right])
    have hn := norm_add_le (a*⟪t,x⟫_ℂ) (b*⟪t,y⟫_ℂ)
    rw [← he, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_norm, norm_mul, norm_mul] at hn
    exact hn
  apply (pow_le_pow_left₀ (sq_nonneg _) h 2).trans
  nlinarith only [sq_nonneg (‖a‖*‖⟪t,y⟫_ℂ‖-‖b‖*‖⟪t,x⟫_ℂ‖)]


/-- A low mode cannot give a vector in the nullspace of the rank-one
approximation. Here μ is the lower bound on the k-th transfer power, r
is the squared visibility bound and ε is an absolute operator error. -/
theorem one_visible {I : Finset ι} {w : ι → ℝ} {v : ι → E}
    {μ r ε : ℝ} {z : E} {L : E →ₗ[ℂ] ℂ}
    (hw : ∀ k ∈ I, 0 ≤ w k)
    (hm : 0 < μ) (hr : 0 < r) (hε : ε < μ * r)
    (h : ∀ x, |gram I w v x - (⟪x,L x • z⟫_ℂ).re| ≤ ε * ‖x‖^2)
    {i : ι} (hi : i ∈ I) (h₁ : μ ≤ w i) (hd : r ≤ ‖v i‖^2) :
    L (v i) ≠ 0 := by
  intro hzero
  have hlow := (row_bound hi hw (v i)).trans (null_bound h hzero)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_norm] at hlow
  have hpos := hr.trans_le hd
  have ha := mul_le_mul h₁ hd hr.le (hm.le.trans h₁)
  have bad := mul_lt_mul_of_pos_right (hε.trans_le ha) hpos
  nlinarith only [bad, hlow]

theorem unique {I : Finset ι} {w : ι → ℝ} {v : ι → E}
    {μ r ε : ℝ} {z : E} {L : E →ₗ[ℂ] ℂ}
    (hw : ∀ k ∈ I, 0 ≤ w k)
    (hm : 0 < μ) (hr : 0 < r) (hε : ε < μ * r)
    (h : ∀ x, |gram I w v x - (⟪x,L x • z⟫_ℂ).re| ≤ ε * ‖x‖^2)
    {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (h₁ : μ ≤ w i) (h₂ : μ ≤ w j)
    (hd : i ≠ j → ∀ a b : ℂ,
        r * (‖a‖^2+‖b‖^2) ≤ ‖a • v i + b • v j‖^2) :
    i = j := by
  by_contra hne
  have hdet := hd hne
  have hnon := one_visible hw hm hr hε h hi h₁ (by simpa using hdet 1 0)
  let a := L (v j)
  let b := -L (v i)
  let y := a • v i + b • v j
  have hnull : L y = 0 := by
    simp [y,a,b]; ring
  have hb : 0 < ‖b‖ := norm_pos_iff.mpr (neg_ne_zero.mpr hnon)
  have hcoef : 0 < ‖a‖^2+‖b‖^2 := by positivity
  have hpos : 0 < ‖y‖^2 := (mul_pos hr hcoef).trans_le (hdet a b)
  have hu := (gram_pair hi hj hne hw h₁ h₂ y).trans (null_bound h hnull)
  have hc : (‖y‖^2)^2 ≤ (‖a‖^2+‖b‖^2)*(‖⟪y,v i⟫_ℂ‖^2+‖⟪y,v j⟫_ℂ‖^2) :=
    pair_cauchy (v i) (v j) a b
  have bad := mul_lt_mul_of_pos_right hε (mul_pos hcoef hpos)
  have ll := mul_le_mul_of_nonneg_right (hdet a b) (mul_pos hm hpos).le
  change r*(‖a‖^2+‖b‖^2) * (μ*‖y‖^2) ≤ ‖y‖^2 * (μ*‖y‖^2) at ll
  nlinarith only [bad, ll, mul_le_mul_of_nonneg_left hc hm.le,
    mul_le_mul_of_nonneg_left hu hcoef.le]


/-- The zero-rank version excludes all slow states away from the low
momentum neighborhood. -/
theorem outside {I : Finset ι} {w : ι → ℝ} {v : ι → E}
    {μ r ε : ℝ} (hw : ∀ k ∈ I, 0 ≤ w k)
    (hm : 0 < μ) (hr : 0 < r) (hε : ε < μ * r)
    (h : ∀ x, |gram I w v x| ≤ ε * ‖x‖^2)
    (hd : ∀ i ∈ I, μ ≤ w i → r ≤ ‖v i‖^2) (i : ι) (hi : i ∈ I) :
    w i < μ := by
  by_contra! hw'
  have H := one_visible (L := 0) (z := 0) hw hm hr hε
    (by simpa using h) hi hw' (hd i hi hw')
  exact H rfl

end IsingDetection
#print axioms IsingDetection.row_bound
#print axioms IsingDetection.gram_pair
#print axioms IsingDetection.pair_cauchy
#print axioms IsingDetection.one_visible
#print axioms IsingDetection.unique
#print axioms IsingDetection.outside

