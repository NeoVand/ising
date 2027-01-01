import IsingBounds.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
The finite system. The only spectral input is the Lee–Yang factorization of Q².
Coefficients are indexed by the set of down spins. The field variable is fugacity.
-/
noncomputable section
open Finset Filter Topology Set
namespace IsingBounds

def partition {V : Type} [Fintype V] (a : Finset V → ℝ) (t : ℝ) : ℝ :=
  ∑ S, a S * t^S.card

structure Box where
  size : ℕ
  hsize : 0 < size
  activity : Finset (Fin size) → ℝ
  empty : activity ∅ = 1
  positive : ∀ S, 0 ≤ activity S
  angle : Fin size → ℝ
  circle : ∀ t : ℝ, (partition activity t)^2 =
    ∏ i, (1 - 2 * t * Real.cos (angle i) + t^2)

namespace Box
variable (b : Box)

def w (_ : Fin b.size) : ℝ := 1 / b.size
def p (r : ℝ) : ℝ := Real.log (partition b.activity r) / b.size
def M := mag b.w b.angle
def G := moment b.w b.angle

lemma w_nonneg : ∀ i, 0 ≤ b.w i := by
  intro i
  unfold w
  positivity

lemma w_sum : ∑ i, b.w i = 1 := by
  have hn : (b.size:ℝ) ≠ 0 := by exact_mod_cast b.hsize.ne'
  simp [w,hn]

theorem partition_pos {t : ℝ} (ht : 0 ≤ t) : 0 < partition b.activity t := by
  unfold partition
  refine Finset.sum_pos' (fun S _ => mul_nonneg (b.positive S) (pow_nonneg ht _)) ?_
  exact ⟨∅,mem_univ _,by simp [b.empty]⟩

lemma p_zero : b.p 0 = 0 := by
  have h : partition b.activity 0 = 1 := by
    unfold partition
    rw [Finset.sum_eq_single ∅]
    · simp [b.empty]
    · intro S _ hne
      simp [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hne))]
    · simp
  simp [p,h]

theorem p_cont : ContinuousOn b.p (Icc 0 1) := by
  have hc : Continuous (partition b.activity) := by unfold partition; fun_prop
  exact (hc.continuousOn.log (fun _ ht => (b.partition_pos ht.1).ne')).div_const _

private lemma denom (a t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < 1 - 2*t*Real.cos a + t^2 := by
  nlinarith [sq_pos_of_pos (sub_pos.mpr ht.2),
    mul_nonneg ht.1.le (sub_nonneg.mpr (Real.cos_le_one a))]

private lemma single (a t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => Real.log (1-2*x*Real.cos a+x^2))
      ((1-poisson t a)/t) t := by
  have hd := denom a t ht
  have h := ((((hasDerivAt_id' t).const_mul 2).mul_const (Real.cos a)).const_sub 1).fun_add
    (hasDerivAt_pow 2 t)
  convert h.log hd.ne' using 1
  have h0 := ht.1
  unfold poisson
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  rw [one_sub_div hd.ne']
  field_simp
  ring

theorem p_deriv (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt b.p ((1 - b.M t)/(2*t)) t := by
  let L (i : Fin b.size) (x : ℝ) := Real.log (1-2*x*Real.cos (b.angle i)+x^2)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (A := L)
    (A' := fun i => (1-poisson t (b.angle i))/t) (fun i _ => single (b.angle i) t ht)
  have heq : b.p =ᶠ[𝓝 t] fun x => (∑ i, L i x)/(2*b.size) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    have hh := congrArg Real.log (b.circle x)
    rw [Real.log_pow, Real.log_prod (fun i _ => (denom (b.angle i) x hx).ne')] at hh
    unfold p L
    rw [← hh]
    push_cast
    ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hn : (b.size:ℝ) ≠ 0 := by exact_mod_cast b.hsize.ne'
  convert hs.div_const (2*b.size) using 1
  unfold M mag w
  rw [← Finset.mul_sum, show (∑ i, (1-poisson t (b.angle i))/t) = (∑ i, (1-poisson t (b.angle i))) * t⁻¹ by simp only [Finset.sum_mul,div_eq_mul_inv], Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_one]
  have h0 := ht.1
  field_simp

theorem M_le_one (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) : b.M t ≤ 1 := by
  rcases h0.eq_or_lt with h|h
  · subst t
    simpa [M, mag, poisson] using b.w_sum.le
  have hp := b.partition_pos h.le
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun S : Finset (Fin b.size) => fun x : ℝ => b.activity S * x^S.card)
    (A' := fun S => b.activity S * ((S.card:ℝ)*t^(S.card-1)))
    (fun S _ => (hasDerivAt_pow S.card t).const_mul (b.activity S))
  have e := (b.p_deriv t ⟨h,h1⟩).unique ((hd.log hp.ne').div_const (b.size:ℝ))
  have hh : 0 ≤ (1-b.M t)/(2*t) := by
    rw [e]
    exact div_nonneg (div_nonneg (Finset.sum_nonneg fun S _ =>
      mul_nonneg (b.positive S) (by positivity)) hp.le) (by positivity)
  exact sub_nonneg.mp ((le_div_iff₀ (by positivity : 0 < 2*t)).mp hh |>.trans' (by simp))

end Box
end IsingBounds
