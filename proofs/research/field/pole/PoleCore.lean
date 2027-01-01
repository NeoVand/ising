import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Section 6.3. Use a logarithm only as a germ at zero. In applications
D(z) = 1 - Φ(q,z). Coefficients are Taylor coefficients, with factorials. -/
noncomputable section
open Metric Filter Topology
namespace Pole

def coeff (D : ℂ → ℂ) (t : ℕ) : ℂ :=
  iteratedDeriv t (fun z => -Complex.log (D z)) 0 / (t.factorial : ℂ)

def quot (D : ℂ → ℂ) (z : ℂ) : ℂ := -(deriv D z / D z)
def kernel (r z : ℂ) : ℂ := (r-z)⁻¹

variable {D : ℂ → ℂ} {R : ℝ}

theorem quot_analytic {z : ℂ} (hD : AnalyticAt ℂ D z) (hz : D z ≠ 0) :
    AnalyticAt ℂ (quot D) z := (hD.deriv.div hD hz).neg

theorem coeff_quot (hD : AnalyticAt ℂ D 0) (h : D 0 = 1) (k : ℕ) :
    ((k+1:ℕ):ℂ) * coeff D (k+1) =
      iteratedDeriv k (quot D) 0 / (k.factorial : ℂ) := by
  have hopen : D 0 ∈ Complex.slitPlane := h ▸ Complex.one_mem_slitPlane
  have he : deriv (fun z => -Complex.log (D z)) =ᶠ[𝓝 0] quot D := by
    filter_upwards [hD.eventually_analyticAt,
      hD.continuousAt.eventually (Complex.isOpen_slitPlane.eventually_mem hopen)]
      with z ha hz
    exact (ha.differentiableAt.hasDerivAt.clog hz).neg.deriv
  rw [coeff,iteratedDeriv_succ',he.iteratedDeriv_eq, Nat.factorial_succ,Nat.cast_mul]
  have ht : ((k+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

theorem kernel_iter (r : ℂ) (k : ℕ) (z : ℂ) (hz : z ≠ r) :
    iteratedDeriv k (kernel r) z = (k.factorial : ℂ) * (r-z)⁻¹^(k+1) := by
  induction k generalizing z with
  | zero => simp [kernel]
  | succ k ih =>
    have he : iteratedDeriv k (kernel r) =ᶠ[𝓝 z]
        fun w => (k.factorial : ℂ) * (r-w)⁻¹^(k+1) := by
      filter_upwards [isOpen_ne.eventually_mem hz] with w hw using ih w hw
    have hne : r-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    have hd : HasDerivAt (fun w : ℂ => r-w) (-1) z :=
      (hasDerivAt_id' z).const_sub r
    have ht := (((hd.inv hne).pow (k+1)).const_mul (k.factorial:ℂ)).deriv
    rw [iteratedDeriv_succ, he.deriv_eq]
    refine ht.trans ?_
    simp only [Pi.inv_apply, Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul,
      neg_neg,one_div,← inv_pow]
    ring

theorem raw_bound {E : ℂ → ℂ} {C : ℝ} (hR : 0 < R)
    (hE : AnalyticOnNhd ℂ E (closedBall 0 R))
    (hC : ∀ z ∈ sphere (0:ℂ) R, ‖E z‖ ≤ C) (k : ℕ) :
    ‖iteratedDeriv k E 0 / (k.factorial:ℂ)‖ ≤ C / R^k := by
  have hd : DiffContOnCl ℂ E (ball 0 R) :=
    (hE.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl
  have hk : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ hk]
  exact (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR hd hC).trans
    (le_of_eq (by ring))

end Pole
#print axioms Pole.quot_analytic
#print axioms Pole.coeff_quot
#print axioms Pole.kernel_iter
#print axioms Pole.raw_bound
