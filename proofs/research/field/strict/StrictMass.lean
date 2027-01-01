import StrictAxial

/-! A sharp upper bound on exp(-m) from the exact periodic drop, the
finite spectral norm bound and the logarithmic short-trace clock. -/
open IsingWind IsingWind.Flat IsingTower IsingCover.Periodic IsingCost
open ShapeSymmetry BulkBridge PeriodChain Filter Spin IsingShort IsingBand Real
open scoped Classical Topology
noncomputable section
namespace DiagonalStrict

theorem trace_power {S : ∀ n, Spectrum n} {g b : ℝ} (hg : 0 < g) (hb : b < g)
    (hs : ∀ᶠ n in atTop, (S n).trace (ticks n) ≤ 1)
    (ho : ∀ᶠ n in atTop, (S n).Gap g) :
    ∀ᶠ n in atTop, (S n).trace n < scale b n := by
  let d := min 1 ((g-b)/(2*g))
  have hd : 0 < d := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
  have hh := clock (show (0:ℝ) < 7 / log 2 from
    div_pos (by norm_num) (log_pos (by norm_num))) ticks_upper hd
  filter_upwards [hh,hs,ho,eventually_gt_atTop 0] with n ht htrace hgap hn
  have hj : ticks n ≤ n := by
    have h := mul_le_mul_of_nonneg_right (show d ≤ 1 from min_le_left _ _)
      (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    rw [one_mul] at h
    exact_mod_cast ht.trans h
  have ha := (S n).tail_bound _ (Finset.Subset.refl _) hj hgap
  have hm := mul_le_mul_of_nonneg_right htrace (exp_pos (-g*((n:ℝ)-ticks n))).le
  rw [one_mul] at hm
  refine (ha.trans hm).trans_lt (exp_lt_exp.mpr ?_)
  have hdn := (le_div_iff₀ (by positivity : 0 < 2*g)).mp
    (show d ≤ (g-b)/(2*g) from min_le_right _ _)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_right ht hg.le,
    mul_le_mul_of_nonneg_right hdn hn'.le,mul_pos (sub_pos.mpr hb) hn']

variable {k h p : ℝ} (hp : Regime p (bond k) (activity k h))
include hp

theorem lower_mass (hh : 0 ≤ h) :
    -log (10/9 * lead p (bond k) (activity k h)) ≤ (physical hp).ξ e₁ := by
  let L := lead p (bond k) (activity k h)
  let g := -log (10/9*L)
  have hL : 0 < L := lead_positive hp
  have hsmall : L < 1/16 := by
    have he : 0 ≤ err p (bond k) (activity k h) := by unfold err; positivity
    exact lt_of_le_of_lt (le_add_of_nonneg_right he) (rate_small hp).2
  have hg : 0 < g := neg_pos.mpr (log_neg (by positivity) (by linarith))
  obtain ⟨S,cube,cyl,hD⟩ := physical_family hp
  have hgap : ∀ᶠ n in atTop, (S n).Gap g := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    let _ : NeZero n := ⟨by omega⟩
    obtain ⟨w,l,D,hw,_,he,_⟩ := hD n hn
    have hb := band_of_perron hn hp hw he D
    intro i hi
    refine ((S n).largest i hi).trans ?_
    change (S n).rho _ ≤ exp (- -log (10/9*L))
    rw [neg_neg,exp_log (by positivity)]
    unfold L
    linarith [(abs_le.mp (hb.1 ((S n).mom i))).2,hp.strict]
  by_contra! hd
  obtain ⟨b,hmb,hbg⟩ := exists_between hd
  have ha := trace_power hg hbg (short_eventually hp hD) hgap
  obtain ⟨n,hn,ht,hlo⟩ :=
    ((eventually_ge_atTop 3).and (ha.and ((axial_drop hp hh).2 b hmb))).exists
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨_,_,_,_,_,_,_,hx,_⟩ := hD n hn
  simp only [TransferBridge.base,TransferBridge.first,NeZero.ne n,↓reduceDIte] at hlo
  rw [← hx] at hlo
  have hbig : 1 ≤ (n:ℝ)^3 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
  have hu := hlo.trans (le_mul_of_one_le_left ((scale_pos b n).le.trans hlo) hbig)
  rw [long_drop hn hp (hD n)] at hu
  unfold Spectrum.winding at hu
  linarith only [hu,ht,(IsingBand.log_error ((S n).trace_nonneg n)).2.1,
    (IsingBand.log_error ((S n).trace_nonneg (2*n))).1]

theorem strict (hh : 0 ≤ h) :
    spinMass k h < (physical hp).ξ face ∧ (physical hp).ξ face < 2*spinMass k h := by
  change axialMass _ _ < _ ∧ _ < 2*axialMass _ _
  rw [← on_axis hp]
  refine ⟨face_long hp,(face_short hp).trans_lt ?_⟩
  have hq := lower_mass hp hh
  let L := lead p (bond k) (activity k h)
  have hl : 0 < L := lead_positive hp
  have hh' : (10/9 * L)^2 < 2 * (9/10 * L)^2 := by
    linarith only [pow_pos hl 2]
  have hu := log_lt_log (by positivity) hh'
  rw [log_pow] at hu
  norm_num only [Nat.cast_ofNat] at hu
  unfold jump
  unfold L at hu
  linarith

end DiagonalStrict
#print axioms DiagonalStrict.trace_power
#print axioms DiagonalStrict.lower_mass
#print axioms DiagonalStrict.strict
