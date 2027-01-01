import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Complex.Basic

/-! Local detection. Conditional positive association and the single-site
energy bound remain inputs. No independence of the spins is required. -/
open Finset
noncomputable section
namespace IsingReveal

/-- Within one fiber of the other pins, p is the probability of the pin,
and u,v are the two conditional probabilities of the revealed site. -/
theorem pin {u v p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (hm : v ≤ u) :
    p*|u-(p*u+(1-p)*v)| + (1-p)*|v-(p*u+(1-p)*v)| =
    2*(p*u-p*(p*u+(1-p)*v)) := by
  rw [abs_of_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hm)] :
    0 ≤ u-(p*u+(1-p)*v)), abs_of_nonpos (by nlinarith :
    v-(p*u+(1-p)*v) ≤ 0)]
  ring

variable {Ω : Type} [Fintype Ω]

/-- Averaging costs at most twice the unconditional covariance, provided
the conditional means on the remaining pins are positively associated. -/
theorem erase (w p u v μ : Ω → ℝ) (hμ : ∀ i, μ i = p i*u i+(1-p i)*v i)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, p i ≤ 1) (hm : ∀ i, v i ≤ u i)
    (hassoc : (∑ i, w i*p i)*(∑ i, w i*μ i) ≤ ∑ i, w i*(p i*μ i)) :
    ∑ i, w i*(p i*|u i-μ i| + (1-p i)*|v i-μ i|) ≤
      2*((∑ i, w i*(p i*u i)) - (∑ i, w i*p i)*(∑ i, w i*μ i)) := by
  have one (i : Ω) : w i*(p i*|u i-μ i| + (1-p i)*|v i-μ i|) =
      2*(w i*(p i*u i)-w i*(p i*μ i)) := by
    rw [hμ, pin (hp i) (hq i) (hm i)]
    ring
  simp_rw [one]
  rw [← mul_sum, sum_sub_distrib]
  linarith


/-- A prefix ratio increment, with a uniform estimate on prefix densities. -/
theorem increment {x y d : ℝ} (hd : d ≤ 1/2) (hx : |x-1| ≤ d) (hy : |y-1| ≤ d) :
    |y/x-1| ≤ 4*d ∧ |y-x-(y/x-1)| ≤ 4*d^2 := by
  have hp : 0 < x := by linarith [(abs_le.mp hx).1]
  have hd0 := (abs_nonneg _).trans hx
  have h : |y/x-1| ≤ 4*d := by
    rw [div_sub_one hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp]
    have a := abs_le.mp hx
    have b := abs_le.mp hy
    rw [abs_le]
    constructor <;> nlinarith
  refine ⟨h,?_⟩
  rw [show y-x-(y/x-1)=(y/x-1)*(x-1) by field_simp, abs_mul]
  exact (mul_le_mul h hx (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Telescope the exact differences of consecutive prefix densities. -/
theorem linearize (N : ℕ) (k : ℕ → ℝ) {d : ℝ} (h0 : k 0 = 1) (hd : d ≤ 1/2)
    (hk : ∀ i ≤ N, |k i-1| ≤ d) :
    |k N - 1 - ∑ i ∈ range N, (k (i+1)/k i-1)| ≤ N*(4*d^2) := by
  have he : k N - 1 = ∑ i ∈ range N, (k (i+1)-k i) := by rw [sum_range_sub, h0]
  rw [he, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine (sum_le_sum (g:=fun _ => 4*d^2) ?_).trans_eq ?_
  · intro i hi
    exact (increment hd (hk i (mem_range.mp hi).le) (hk (i+1) (mem_range.mp hi))).2
  · simp


/-- Omega can be the product of two spin layers, w the product law and
F the product of the test function and its conjugate. -/
def avg (w : Ω → ℝ) (F : Ω → ℂ) (D : Ω → ℝ) :=
  ∑ i, ((w i * D i : ℝ) : ℂ) * F i

lemma avg_bound (w : Ω → ℝ) (F : Ω → ℂ) (D : Ω → ℝ) {M : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, ‖F i‖ ≤ M) :
    ‖avg w F D‖ ≤ (∑ i, w i*|D i|)*M := by
  unfold avg
  rw [sum_mul]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw i)]
  exact mul_le_mul_of_nonneg_left (hf i) (mul_nonneg (hw i) (abs_nonneg _))

lemma avg_sub (w : Ω → ℝ) (F : Ω → ℂ) (D L : Ω → ℝ) :
    avg w F (fun i => D i - L i) = avg w F D - avg w F L := by
  simp [avg,mul_sub,sub_mul,sum_sub_distrib]

lemma avg_sum (w : Ω → ℝ) (F : Ω → ℂ) (N : ℕ) (D : ℕ → Ω → ℝ) :
    avg w F (fun i => ∑ j ∈ range N, D j i) = ∑ j ∈ range N, avg w F (D j) := by
  simp only [avg,mul_sum,Complex.ofReal_sum,sum_mul]
  rw [sum_comm]

/-- The lower signal bound forces a large local test, uniformly in the
dimension of the low eigenspace. The erasure error is per site, in L1. -/
theorem witness (N : ℕ) (w : Ω → ℝ) (F : Ω → ℂ) (k : ℕ → Ω → ℝ)
    (L : ℕ → Ω → ℝ) {d M ε r : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (hf : ∀ i, ‖F i‖ ≤ M) (hm : 0 ≤ M)
    (h0 : ∀ i, k 0 i = 1) (hd : d ≤ 1/2) (hk : ∀ j ≤ N, ∀ i, |k j i-1| ≤ d)
    (hl : ∀ j < N, ∑ i, w i*|(k (j+1) i / k j i-1) - L j i| ≤ ε)
    (signal : N*(4*d^2)*M + N*(ε*M+r) < ‖avg w F (fun i => k N i-1)‖) :
    ∃ j < N, r < ‖avg w F (L j)‖ := by
  let D := fun j i => k (j+1) i/k j i - 1
  let B := fun i => k N i - 1
  let S := fun i => ∑ j ∈ range N, D j i
  have he : ‖avg w F B - avg w F S‖ ≤ N*(4*d^2)*M := by
    rw [← avg_sub]
    refine (avg_bound _ _ _ hw hf).trans (mul_le_mul_of_nonneg_right ?_ hm)
    calc
      _ ≤ ∑ i, w i * (N*(4*d^2)) := by
        apply sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (linearize N (fun j => k j i)
          (h0 i) hd (fun j hj => hk j hj i)) (hw i)
      _ = _ := by rw [← sum_mul,hn,one_mul]
  by_contra! hb
  have hs : ‖avg w F S‖ ≤ N*(ε*M+r) := by
    unfold S
    rw [avg_sum]
    apply (norm_sum_le ..).trans
    refine (sum_le_sum (g:=fun _ => ε*M+r) ?_).trans_eq (by simp [mul_add])
    intro j hj
    have hx := avg_bound w F (fun i => D j i - L j i) hw hf
    rw [avg_sub] at hx
    exact (norm_le_norm_sub_add (avg w F (D j)) (avg w F (L j))).trans
      (add_le_add (hx.trans (mul_le_mul_of_nonneg_right (hl j (mem_range.mp hj)) hm))
        (hb j (mem_range.mp hj)))
  exact (not_lt.mpr ((norm_le_norm_sub_add (avg w F B) (avg w F S)).trans (add_le_add he hs))) signal

end IsingReveal
#print axioms IsingReveal.pin
#print axioms IsingReveal.erase
#print axioms IsingReveal.increment
#print axioms IsingReveal.linearize
#print axioms IsingReveal.avg_bound
#print axioms IsingReveal.avg_sub
#print axioms IsingReveal.avg_sum
#print axioms IsingReveal.witness

