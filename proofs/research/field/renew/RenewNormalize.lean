import RenewDefect
import LocalDirectional

/-! A mass defect would improve the exact asymptotic decay of the
Hamiltonian covariance. This argument uses neither a prefactor estimate
nor a lower bound of Ornstein–Zernike type. -/
noncomputable section
open Finset Real IsingBand WindingBand IsingCyclic Filter Topology
open scoped Classical
namespace FieldParity.Local.Renew
variable {p : Pole.Law} {a c m κ h : ℝ}
open IsingWind.Flat TilePressure

/-- First/last cut estimate with the transverse constraint discarded.
At height zero the empty word has weight one. -/
def CapBound (p : Pole.Law) (κ h m c D : ℝ) :=
  ∀ n : ℕ, C h (cubicK κ) (n • axis 0) 0 * exp (m*n) ≤
    D * (rate c n + conv (rate c) (conv (words p) (rate c)) n)

theorem no_faster (hk : 0 < κ) (hh : 0 ≤ h) (ha : 0 < a) :
    ¬ Summable (fun n : ℕ => C h (cubicK κ) (n • axis 0) 0 *
      exp (lengthRate hk hh (axis 0)*n) * exp (a*n)) := by
  intro hs
  let m := lengthRate hk hh (axis 0)
  have he : m+a ≤ m := by
    apply ge_of_tendsto (inverse_length hk hh (axis 0))
    filter_upwards [hs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one),
      eventually_gt_atTop (0:ℕ)] with n hn hn'
    have hf : 0 < C h (cubicK κ) (n • axis 0) 0 := (physicalCorrelation hk hh).pos _
    have hlog := log_le_log (mul_pos (mul_pos hf (exp_pos _)) (exp_pos _)) hn.le
    rw [log_mul (by positivity) (by positivity),log_mul hf.ne' (by positivity),
      log_exp,log_exp,log_one] at hlog
    rw [le_div_iff₀ (by positivity : (0:ℝ) < n)]
    unfold m
    linarith only [hlog]
  linarith

theorem caps_summable {b D : ℝ} (hb : b < c) (H : CapBound p κ h m c D)
    (hk : 0 < κ) (hh : 0 ≤ h) (hw : Summable (weigh b (words p))) :
    Summable (fun n : ℕ => C h (cubicK κ) (n • axis 0) 0 * exp (m*n) * exp (b*n)) := by
  have hr : Summable (weigh b (rate c)) := by
    apply (summable_pow_mul_exp_neg_nat_mul 0 (sub_pos.mpr hb)).congr
    intro n
    rw [weigh,rate,← exp_add,pow_zero,one_mul]
    ring_nf
  have ht : Summable (weigh b (conv (rate c) (conv (words p) (rate c)))) := by
    rw [weigh_conv,weigh_conv]
    exact (conv_hasSum hr.hasSum (conv_hasSum hw.hasSum hr.hasSum)).summable
  apply Summable.of_nonneg_of_le _ _ ((hr.add ht).mul_left D)
  · intro n
    exact mul_nonneg (mul_nonneg ((physicalCorrelation hk hh).pos _).le (exp_pos _).le)
      (exp_pos _).le
  intro n
  apply (mul_le_mul_of_nonneg_right (H n) (exp_pos (b*n)).le).trans
  simp only [weigh,mul_assoc,add_mul,le_refl]

theorem normalize {D : ℝ} (hk : 0 < κ) (hh : 0 ≤ h)
    (hp : Pole.Positive p) (hs : SubLaw p) (ha : 0 < a) (hm : Pole.Moment p a)
    (hc : 0 < c) (H : CapBound p κ h (lengthRate hk hh (axis 0)) c D) :
    HasSum (Pole.massAt p) 1 := by
  rcases mass_iff hp ha hm hs with done | defect
  · exact done
  obtain ⟨b,hb,hbc,hw⟩ := subcritical hp ha hm defect hc
  exact False.elim (no_faster hk hh hb (caps_summable hbc H hk hh hw))

end FieldParity.Local.Renew
#print axioms FieldParity.Local.Renew.no_faster
#print axioms FieldParity.Local.Renew.normalize
