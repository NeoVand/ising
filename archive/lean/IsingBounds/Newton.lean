import IsingBounds.NewtonDefs
import IsingBounds.Fejer
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Computing the normalized cosine moments without solving for roots

The normalized moments of a box are the coefficients of its negative
logarithmic derivative divided by the number of sites. Newton's identities
therefore determine every prefix from the corresponding activity sums.
-/
noncomputable section
open Finset Filter Topology
namespace IsingBounds

private lemma real_powerSeries_product {f g : ℕ → ℝ} {t x y : ℝ}
    (hf : HasSum (fun n => f n * t^n) x) (hg : HasSum (fun n => g n * t^n) y) :
    HasSum (fun n => (∑ k ∈ range (n+1), f k * g (n-k)) * t^n) (x*y) := by
  have hf' := summable_norm_iff.mpr hf.summable
  have hg' := summable_norm_iff.mpr hg.summable
  have h := (summable_sum_mul_range_of_summable_norm'
    hf' hf.summable hg' hg.summable).hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf' hg',
    hf.tsum_eq, hg.tsum_eq] at h
  refine h.congr_fun ?_
  intro n
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k + (n-k) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))
  calc
    _ = f k * g (n-k) * (t^k * t^(n-k)) := by rw [← pow_add, hkn]
    _ = _ := by ring

private lemma real_powerSeries_constant {c : ℕ → ℝ}
    (h : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasSum (fun j => c j * t^j) 0) : c 0 = 0 := by
  have hs := summable_norm_iff.mpr (h (1/2) (by constructor <;> norm_num)).summable
  have ht : Tendsto (fun t : ℝ => ∑' j, c j * t^j) (𝓝[>] 0)
      (𝓝 (∑' j, c j * (0:ℝ)^j)) := by
    apply tendsto_tsum_of_dominated_convergence
      (f := fun (t : ℝ) (j : ℕ) => c j * t^j) hs
    · intro j
      exact tendsto_nhdsWithin_of_tendsto_nhds
        (show ContinuousAt (fun t : ℝ => c j * t^j) 0 by fun_prop)
    · filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with t ht j
      simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos ht.1, abs_of_pos (show (0:ℝ) < 1/2 by norm_num)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 _) (abs_nonneg _)
  have hz : Tendsto (fun t : ℝ => ∑' j, c j * t^j) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    exact (h t ht).tsum_eq.symm
  have he := tendsto_nhds_unique ht hz
  rw [tsum_eq_single 0 (fun j hj => by simp [zero_pow hj])] at he
  simpa using he

private lemma real_powerSeries_zero {c : ℕ → ℝ}
    (h : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasSum (fun j => c j * t^j) 0) (n : ℕ) :
    c n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    suffices c (0+n) = 0 by simpa using this
    apply real_powerSeries_constant (c := fun j => c (j+n))
    intro t ht
    have hu := ((hasSum_nat_add_iff' n).mpr (h t ht)).div_const (t^n)
    rw [sum_eq_zero (fun i hi => by rw [ih i (mem_range.mp hi), zero_mul]),
      sub_zero, zero_div] at hu
    refine hu.congr_fun ?_
    intro j
    rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero n ht.1.ne')]

namespace Box
variable (b : Box)

/-- Coefficient of `t^n` in the partition polynomial, by activity sums. -/
def coeff (n : ℕ) : ℝ := ∑ S : Finset (Fin b.size), if S.card = n then b.activity S else 0

@[simp] theorem coeff_zero : b.coeff 0 = 1 := by
  simp [coeff, b.empty]

theorem coeff_hasSum (f : ℕ → ℝ) :
    HasSum (fun n => b.coeff n * f n)
      (∑ S : Finset (Fin b.size), b.activity S * f S.card) := by
  have h := hasSum_sum (s := univ)
    (f := fun (S : Finset (Fin b.size)) (n : ℕ) =>
      if S.card = n then b.activity S * f S.card else 0)
    (a := fun S => b.activity S * f S.card)
    (fun S _ => hasSum_ite_eq' S.card (b.activity S * f S.card))
  refine h.congr_fun ?_
  intro n
  rw [coeff, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S _
  by_cases he : S.card = n <;> simp [he]

theorem G_hasSum {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasSum (fun k : ℕ => b.G (k+1) * t^k) ((b.M t-1)/(2*t)) := by
  let s := b.M t / (1-t)^2
  have hs : HasSum (fun k : ℕ => D b.G (k+1) * t^k) s :=
    D_hasSum b.w b.angle b.w_sum ht.1.le ht.2
  have ht0 := ht.1.ne'
  have ht1 := (sub_pos.mpr ht.2).ne'
  have h₀ : HasSum (fun k : ℕ => D b.G k * t^k) (t*s) := by
    apply (hasSum_nat_add_iff' 1).mp
    simp only [Finset.sum_range_one, show D b.G 0 = 0 by simp [D], zero_mul, sub_zero]
    refine (hs.mul_left t).congr_fun ?_
    intro k
    rw [pow_succ]
    ring
  have h₂ : HasSum (fun k : ℕ => D b.G (k+2) * t^k) ((s-1)/t) := by
    have h := ((hasSum_nat_add_iff' 1).mpr hs).div_const t
    simp only [Finset.sum_range_one, zero_add, show D b.G 1 = 1 by simp [D],
      pow_zero, mul_one] at h
    refine h.congr_fun ?_
    intro k
    rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ ht0]
  have he : (b.M t - 1)/(2*t) = ((s-1)/t - 2*s + t*s)/2 := by
    unfold s
    field_simp
    ring
  rw [he]
  refine (((h₂.sub (hs.mul_left 2)).add h₀).div_const 2).congr_fun ?_
  intro k
  rw [D_recurrence]
  ring

/-- Derivative of the ordinary partition polynomial as a shifted coefficient sum. -/
theorem coeff_deriv_hasSum {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasSum (fun k : ℕ => (((k:ℝ)+1) * b.coeff (k+1)) * t^k)
      (partition b.activity t * ((1 - b.M t)/(2*t)) * b.size) := by
  have hp := b.partition_pos ht.1.le
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun S : Finset (Fin b.size) => fun x : ℝ => b.activity S * x^S.card)
    (A' := fun S => b.activity S * ((S.card:ℝ)*t^(S.card-1)))
    (fun S _ => (hasDerivAt_pow S.card t).const_mul (b.activity S))
  have he := (b.p_deriv t ht).unique ((hd.log hp.ne').div_const (b.size:ℝ))
  have hs : (b.size:ℝ) ≠ 0 := by exact_mod_cast b.hsize.ne'
  have h := (hasSum_nat_add_iff' 1).mpr
    (b.coeff_hasSum (fun n => (n:ℝ)*t^(n-1)))
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero] at h
  convert h.congr_fun (g := fun k : ℕ => (((k:ℝ)+1) * b.coeff (k+1)) * t^k)
    (by intro k; simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]; ring) using 1
  rw [he]
  unfold partition at hp ⊢
  field_simp

/-- Newton identity obtained from the logarithmic derivative of `Q`. -/
theorem newton (n : ℕ) :
    (∑ k ∈ range (n+1), b.G (k+1) * b.coeff (n-k)) * (b.size:ℝ) +
      ((n:ℝ)+1) * b.coeff (n+1) = 0 := by
  refine real_powerSeries_zero (c := fun j =>
    (∑ k ∈ range (j+1), b.G (k+1) * b.coeff (j-k)) * (b.size:ℝ) +
      ((j:ℝ)+1) * b.coeff (j+1)) ?_ n
  intro t ht
  have hq : HasSum (fun k : ℕ => b.coeff k * t^k) (partition b.activity t) :=
    b.coeff_hasSum (fun k => t^k)
  have h := ((real_powerSeries_product (f := fun k => b.G (k+1)) (g := b.coeff)
    (b.G_hasSum ht) hq).mul_right (b.size:ℝ)).add (b.coeff_deriv_hasSum ht)
  convert h.congr_fun (g := fun j =>
    ((∑ k ∈ range (j+1), b.G (k+1) * b.coeff (j-k)) * (b.size:ℝ) +
      ((j:ℝ)+1) * b.coeff (j+1))*t^j) (by intro j; ring) using 1
  ring

/-- Only the first n+1 partition coefficients are needed to compute the
(n+1)-st Fourier moment. -/
theorem newton_recursion (n : ℕ) :
    b.G (n+1) = -(((n:ℝ)+1) * b.coeff (n+1)) / (b.size:ℝ)
      - ∑ k ∈ range n, b.G (k+1) * b.coeff (n-k) := by
  have h := b.newton n
  rw [Finset.sum_range_succ, Nat.sub_self, b.coeff_zero, mul_one] at h
  have hs : (b.size:ℝ) ≠ 0 := by exact_mod_cast b.hsize.ne'
  rw [eq_sub_iff_add_eq, eq_div_iff hs]
  linarith

/-- Matching activity prefixes on equally large boxes fixes the corresponding
prefix of the spectral data, independently of any choice of root ordering. -/
theorem G_prefix (b' : Box) (hs : b.size = b'.size) {m : ℕ}
    (hcoeff : ∀ k ≤ m, b.coeff k = b'.coeff k) (n : ℕ) (hn : n < m) :
    b.G (n+1) = b'.G (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [b.newton_recursion, b'.newton_recursion, hcoeff (n+1) hn, hs]
    congr 1
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    rw [ih k hk' (lt_trans hk' hn), hcoeff (n-k) (by omega)]

open PowerSeries

private lemma total_spin (S : Finset (Fin b.size)) :
    ∑ v, b.spin v S = (S.card:ℝ) := by
  unfold spin
  rw [← Finset.sum_filter]
  simp

private lemma coeff_denominator (n : ℕ) :
    PowerSeries.coeff n (b.weighted (fun _ => 1)) = b.coeff n := by
  unfold weighted coeff
  rw [map_sum]
  apply sum_congr rfl
  intro S _
  simp only [coeff_C_mul_X_pow, mul_one, eq_comm (a := n)]

private lemma coeff_total_spin (n : ℕ) :
    PowerSeries.coeff n (∑ v, b.weighted (b.spin v)) = (n:ℝ) * b.coeff n := by
  unfold weighted coeff
  rw [Finset.sum_comm, map_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro S _
  simp only [map_sum, coeff_C_mul_X_pow]
  by_cases he : S.card = n
  · subst n
    simp only [↓reduceIte, ← Finset.mul_sum, total_spin]
    ring
  · simp [he, Ne.symm he]

private lemma total_expect :
    ∑ v, b.expect (b.spin v) =
      PowerSeries.mk (fun k => if k = 0 then 0 else b.G k) * C (-(b.size:ℝ)) := by
  let H := PowerSeries.mk (fun k => if k = 0 then 0 else b.G k)
  let Q := b.weighted (fun _ => 1)
  have he : ∑ v, b.weighted (b.spin v) = H * Q * C (-(b.size:ℝ)) := by
    apply PowerSeries.ext
    intro n
    rw [coeff_total_spin, coeff_mul_C, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i H * PowerSeries.coeff j Q)]
    cases n with
    | zero => simp [H]
    | succ n =>
      rw [Finset.sum_range_succ']
      simp only [H, Q, PowerSeries.coeff_mk, coeff_denominator,
        Nat.succ_ne_zero, ↓reduceIte, zero_mul, add_zero, Nat.add_sub_add_right, Nat.cast_succ]
      linarith [b.newton n]
  unfold expect
  rw [← Finset.sum_mul, he]
  have hQ : Q * Q⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [Q])
  change H * Q * C (-(b.size:ℝ)) * Q⁻¹ = H * C (-(b.size:ℝ))
  calc
    _ = H * C (-(b.size:ℝ)) * (Q * Q⁻¹) := by ring
    _ = _ := by rw [hQ, mul_one]

/-- Spectral Fourier moments equal minus the site-averaged formal occupation
coefficients. This gives the bridge to local stabilization arguments. -/
theorem G_spin (n : ℕ) (hn : 0 < n) :
    b.G n = -(∑ v, PowerSeries.coeff n (b.expect (b.spin v))) / (b.size:ℝ) := by
  rw [← map_sum, total_expect, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk,
    ite_eq_right hn.ne']
  have hs : (b.size:ℝ) ≠ 0 := by exact_mod_cast b.hsize.ne'
  field_simp

end Box
end IsingBounds
