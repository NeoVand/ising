import MassEstimator
import Local
open Finset Filter Real Asymptotics IsingBand IsingShort
open IsingBridge IsingLocal IsingLocal.Control IsingLaplace
noncomputable section
namespace Spin

/-! # Joining the actual finite transfer to the saddle estimate

The hypotheses below are the comparison of scalar moments to a bulk
pole, the off-patch bound when needed, the bulk quadrature error and
the third-rule error. The physical spectrum already has the required
multiplicity and trace estimates, so there is no Gram-test hypothesis
in the interior patch. -/

variable {S : ∀ n, Spectrum n} {r : ∀ n, Mom n → ℝ}

theorem sparse_transfer {m ε : ℝ} (p : Control m ε) (hm : 0 < m) (he : 0 < ε)
    (hg : ∀ᶠ n : ℕ in atTop, (S n).Gap (3*m/4))
    (ht : ∀ᶠ n : ℕ in atTop, (S n).Sparse (m+ε))
    (hi : ∀ᶠ n in atTop, p.Input (S n) (r n)) :
    ∀ᶠ n in atTop, |(S n).band n - grid (r n)| ≤
      (p.cost * exp (m-p.gain/4) + 1) * rate (m+min (p.gain/2) (p.b/2)) n := by
  have hc : ∀ᶠ n in atTop, ∀ q, |hybrid (S n) (r n) q| ≤ exp (-m) ∧
      |(S n).rho q - hybrid (S n) (r n) q| ≤ p.cost * rate p.gain n := by
    filter_upwards [hg,ht,hi] with n g t i
    intro q
    rcases i q with ⟨h,⟨a⟩⟩ | ⟨a⟩
    · rw [hybrid,ite_eq_left h,sub_self,abs_zero,abs_of_nonneg
        (show 0 ≤ (S n).rho q from (S n).nonneg _ ((S n).pick_mem q))]
      exact ⟨(off a).trans (exp_le_exp.mpr (by linarith [p.hb])),
        mul_nonneg p.nonneg (rate_pos _ _).le⟩
    · obtain ⟨a⟩ := a
      have hx := (exp_pos _).trans_le a.hx
      rw [hybrid,ite_eq_right hx.ne',abs_of_pos hx]
      exact ⟨a.upper,p.near hm he t g a⟩
  have h := grid_bound (S:=S) (r:=fun n => hybrid (S n) (r n)) (p.pos he) p.nonneg
    (hc.mono fun _ a q => (a q).1) (hc.mono fun _ a q => (a q).2)
  filter_upwards [h, hi, eventually_ge_atTop 1, cube_cost p.hb] with n a i hn hs
  rw [add_mul,one_mul]
  refine (abs_sub_le _ (grid (hybrid (S n) (r n))) _).trans (add_le_add ?_ ?_)
  · exact a.trans (mul_le_mul_of_nonneg_left
      (rate_anti (add_le_add_right (min_le_left _ _) _) n) (mul_nonneg p.nonneg (exp_pos _).le))
  · exact (p.cutoff i hn hs).trans (rate_anti (add_le_add_right (min_le_right _ _) _) n)



variable {κ h p δ C bulk : ℝ} {cube cyl : ℕ → ℝ}

theorem amplitude_from_image (hr : Regime p (bond κ) (activity κ h))
    (hD : ∀ k, PhysicalData κ h k (S k) (cube k) (cyl k))
    (w : Well) (hd : 0 < δ) (hc : 0 ≤ C)
    (himage : ∀ᶠ n in atTop, |(S n).band n - image w (spinMass κ h) n| ≤
      C * rate (spinMass κ h+δ) n)
    (hthird : ∀ᶠ n : ℕ in atTop, |(n : ℝ)^3 * (cube n - bulk) - 3 * (S n).winding| ≤
      C * rate (spinMass κ h+δ) n) :
    (fun n => normalized w (spinMass κ h) cube bulk n - (1+w.c₁/n)) =O[atTop]
      (fun n : ℕ => ((n:ℝ)^2)⁻¹) := by
  let m := spinMass κ h
  let d := min δ (IsingBand.gain m (log 2))
  have hpos : 0 < d := lt_min hd (gain_pos (mass_pos hr) (log_pos (by norm_num)))
  apply normalize_error w hpos (show 0 ≤ 4*C+6 by positivity)
  filter_upwards [hthird,himage,bulk_band_approximation hr hD] with n ha hb hz
  have h1 := mul_le_mul_of_nonneg_left
    (rate_anti (add_le_add_right (show d ≤ δ from min_le_left _ _) m) n) hc
  have h2 := rate_anti (add_le_add_right
    (show d ≤ IsingBand.gain m (log 2) from min_le_right _ _) m) n
  obtain ⟨a,b⟩ := abs_le.mp ha
  obtain ⟨c,e⟩ := abs_le.mp hb
  obtain ⟨f,g⟩ := abs_le.mp hz.wind
  rw [abs_le]
  unfold m at *
  constructor <;> linarith

theorem amplitude_from_local (hr : Regime p (bond κ) (activity κ h))
    (hD : ∀ k, PhysicalData κ h k (S k) (cube k) (cyl k))
    (w : Well) (a : Control (spinMass κ h) (log 2)) (hd : 0 < δ) (hc : 0 ≤ C)
    (hi : ∀ᶠ n in atTop, a.Input (S n) (r n))
    (hq : ∀ᶠ n in atTop, |grid (r n) - image w (spinMass κ h) n| ≤
      C * rate (spinMass κ h+δ) n)
    (hthird : ∀ᶠ n : ℕ in atTop, |(n : ℝ)^3 * (cube n - bulk) - 3 * (S n).winding| ≤
      C * rate (spinMass κ h+δ) n) :
    (fun n => normalized w (spinMass κ h) cube bulk n - (1+w.c₁/n)) =O[atTop]
      (fun n : ℕ => ((n:ℝ)^2)⁻¹) := by
  let d := min (a.gain/2) (a.b/2)
  let M := a.cost * exp (spinMass κ h-a.gain/4) + 1
  have he : 0 < log 2 := log_pos (by norm_num)
  have hp : 0 < d := lt_min (half_pos (a.pos he)) (half_pos a.hb)
  have hn : 0 ≤ M := add_nonneg (mul_nonneg a.nonneg (exp_pos _).le) zero_le_one
  have hs := bulk_spectral_bounds hr hD
  have ht := sparse_transfer a (mass_pos hr) he (hs.mono fun _ l => l.1)
    (hs.mono fun _ l => l.2) hi
  apply amplitude_from_image hr hD w (lt_min hp hd) (add_nonneg hn hc)
  · filter_upwards [ht,hq] with n b c
    rw [add_mul]
    exact (abs_sub_le _ (grid (r n)) _).trans (add_le_add
      (b.trans (mul_le_mul_of_nonneg_left
        (rate_anti (add_le_add_right (min_le_left d δ) _) n) hn))
      (c.trans (mul_le_mul_of_nonneg_left
        (rate_anti (add_le_add_right (min_le_right d δ) _) n) hc)))
  · filter_upwards [hthird] with n b
    exact b.trans (mul_le_mul (le_add_of_nonneg_left hn)
      (rate_anti (add_le_add_right (min_le_right d δ) _) n)
      (rate_pos _ _).le (add_nonneg hn hc))

end Spin

#print axioms Spin.sparse_transfer
#print axioms Spin.amplitude_from_image
#print axioms Spin.amplitude_from_local
