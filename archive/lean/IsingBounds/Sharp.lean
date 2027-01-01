import IsingBounds.SharpWeights
import IsingBounds.SharpBox
import IsingBounds.SharpScalar
import IsingBounds.SharpProfile
import IsingBounds.Cycles

/-! # Conditional sharp minimax interval
The remaining analytic inputs are kept explicit: the Fourier-transform pair
and the integral identities of the manuscript, and the field curvature sign.
No statistical hypothesis, critical asymptotics, or numerical data are used.
-/
noncomputable section
open MeasureTheory Filter Topology
namespace IsingBounds.Sharp

def halfTransform (a : ℝ → ℝ) (x : ℝ) :=
  ∫ s in (0:ℝ)..1, a s * Real.cos (s*x)

def kernel (a : ℝ → ℝ) (x : ℝ) :=
  (halfTransform a |x| + correction |x|) / Real.pi

def decay (n : ℕ) := Real.exp (-(7/4)/(n:ℝ))

/-- The analytic identities used in the sign proof. Integrability and the
cosine inversion formula are separate from nonnegativity. -/
structure Transform (a : ℝ → ℝ) (n : ℕ) : Prop where
  integrable : IntervalIntegrable a volume 0 1
  positive : ∀ s ∈ Set.Ioo (0:ℝ) 1, 0 ≤ a s
  symmetry : ∀ s ∈ Set.Ioo (0:ℝ) 1, a s + a (1-s) = 1
  linear : ∀ s ∈ Set.Ioo (0:ℝ) 1, 1-a s ≤ 7/5*s
  parts : ∀ x : ℝ, 0 < x → ∃ I J : ℝ, 0 ≤ I ∧ 0 ≤ J ∧ x^2*J ≤ I ∧
    x^2*I ≤ 139/100 ∧ (138/100)/(x^2+8) ≤ I ∧
    halfTransform a x = (1-Real.cos x)*I + 2*x*Real.sin x*J
  kernelInt : Integrable (kernel a)
  inversionZero : (∫ x, kernel a x) = 1
  inversion : ∀ j : ℕ, 1 ≤ j →
    (∫ x, kernel a x * Real.cos ((j:ℝ)*x/n)) =
      weight n j + (17/10/(n:ℝ)^3)*(j:ℝ)^3*(decay n)^j

/-- The remaining transform obligations for the explicit choice of a. -/
theorem of_profile {n : ℕ} (hn : 0 < n)
    (hparts : ∀ x : ℝ, 0 < x → ∃ I J : ℝ, 0 ≤ I ∧ 0 ≤ J ∧ x^2*J ≤ I ∧
      x^2*I ≤ 139/100 ∧ (138/100)/(x^2+8) ≤ I ∧
      halfTransform profile x = (1-Real.cos x)*I + 2*x*Real.sin x*J)
    (hint : Integrable (kernel profile))
    (hinv : ∀ s : ℝ, 0 ≤ s → (∫ x, kernel profile x * Real.cos (s*x)) =
        profile s + (17/10)*s^3*Real.exp (-(7/4)*s)) :
    Transform profile n := by
  refine ⟨profile_integrable, profile_nonneg, profile_symm, profile_linear, hparts, hint, ?_, ?_⟩
  · simpa using hinv 0 le_rfl
  · intro j hj
    have h := hinv ((j:ℝ)/n) (by positivity)
    simp_rw [div_mul_eq_mul_div] at h
    rw [h, profile_weight hn hj, decay, ← Real.exp_nat_mul,
      show -(7/4:ℝ)*((j:ℝ)/n) = j*(-(7/4:ℝ)/n) by ring]
    ring

theorem kernel_nonneg {a : ℝ → ℝ} {n : ℕ} (h : Transform a n) (x : ℝ) :
    0 ≤ kernel a x := by
  unfold kernel
  apply div_nonneg _ Real.pi_pos.le
  have hb := cosine_bound h.integrable h.positive h.symmetry h.linear |x|
  change 1/2-|x|^2/20 ≤ halfTransform a |x| at hb
  rcases eq_or_lt_of_le (abs_nonneg x) with hx | hx
  · rw [← hx] at hb ⊢
    exact add_nonneg (by linarith) (by norm_num [correction])
  obtain ⟨I,J,hI,hJ,hJI,hU,hL,he⟩ := h.parts |x| hx
  rw [he] at hb ⊢
  exact integral_nonneg hx.le hI hJ hJI hU hL (fun _ => hb)

def Curvature (G : ℕ → ℝ) : Prop :=
  ∀ t ∈ Set.Ioo (0:ℝ) 1, (∑' j : ℕ, (j:ℝ)^2 * G j * t^j) ≤ 0

theorem zero_lower (b : Box) {a : ℝ → ℝ} {n : ℕ} (hn : 0 < n)
    (H : Transform a n) (hg : Curvature b.G) :
    upper b.G n 1 - Real.log 2/(n:ℝ) ≤ b.p 1 := by
  have hlim : ContinuousWithinAt b.p (Set.Iio 1) 1 := by
    have hc : Continuous (partition b.activity) := by unfold partition; fun_prop
    exact ((hc.continuousAt.log (b.partition_pos zero_le_one).ne').div_const _).continuousWithinAt
  let f (r : ℝ) := ∑ j ∈ Finset.range n, coeff b.G r j * weight n j
  have hf : Continuous f := by unfold f coeff; fun_prop
  have h : -b.p 1 ≤ f 1 := by
    refine le_of_tendsto_of_tendsto hlim.neg hf.continuousAt.continuousWithinAt ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
    have hq : 0 < decay n := Real.exp_pos _
    have hq1 : decay n < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
      (by norm_num) (by positivity))
    have ht : r*decay n ∈ Set.Ioo (0:ℝ) 1 := ⟨mul_pos hr.1 hq,
      (mul_lt_of_lt_one_right hr.1 hq1).trans hr.2⟩
    rw [Pi.neg_apply, ← (box_sum b hr.1.le hr.2).tsum_eq]
    exact pressure_lower (kernel a) b.G r n (weight n) (decay n) (17/10/(n:ℝ)^3) H.kernelInt (kernel_nonneg H)
      H.inversionZero (fun j hj => by simp [weight, not_lt.mpr hj]) (by positivity)
      H.inversion (box_abs b hr.1.le hr.2) (box_min b hr.1.le hr.2 n)
      (box_curvature_summable b ht.1.le ht.2) (hg _ ht)
  simp only [f,coeff,one_pow,mul_one] at h
  rw [expansion _ hn]
  linarith

/-- Monotonicity of the filter loss extends the zero-field constant. -/
theorem loss_mono (b : Box) {n : ℕ} (hn : 0 < n) :
    MonotoneOn (upper b.G n - b.p) (Set.Icc (0:ℝ) 1) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun t => (1-filt b.G n t)/(2*t) - (1-b.M t)/(2*t))
    (convex_Icc _ _) ((upper_continuousOn _ _).sub b.p_cont)
  · rw [interior_Icc]
    exact fun t ht => ((upper_hasDerivAt _ _ hn t ht.1).sub (b.p_deriv t ht)).hasDerivWithinAt
  · rw [interior_Icc]
    intro t ht
    have h : 0 ≤ b.M t - filt b.G n t :=
      (filt_bounds_relative b.w b.angle b.w_nonneg b.w_sum n hn t ht.1 ht.2).1
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (by linarith) (by linarith [ht.1]))

theorem interval (b : Box) {a : ℝ → ℝ} {n : ℕ} (hn : 0 < n)
    (H : Transform a n) (hg : Curvature b.G) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ upper b.G n r - b.p r ∧
    upper b.G n r - b.p r ≤ min (Real.log 2/n) (width n r) := by
  have hb := b.interval hn hr
  have hz := zero_lower b hn H hg
  have hm := loss_mono b hn hr (Set.right_mem_Icc.mpr zero_le_one) hr.2
  simp only [Pi.sub_apply] at hm
  exact ⟨hb.1, le_min (by linarith) hb.2⟩

theorem midpoint (b : Box) {a : ℝ → ℝ} {n : ℕ} (hn : 0 < n)
    (H : Transform a n) (hg : Curvature b.G) :
    |(upper b.G n 1 - Real.log 2/(2*n)) - b.p 1| ≤ Real.log 2/(2*n) := by
  have h := zero_lower b hn H hg
  have hu := (b.interval hn (Set.right_mem_Icc.mpr zero_le_one)).1
  rw [show Real.log 2/(2*(n:ℝ)) = Real.log 2/n/2 by ring]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem indistinguishable (b d : Box) {a : ℝ → ℝ} {n : ℕ} (hn : 0 < n)
    (H : Transform a n) (hb : Curvature b.G) (hd : Curvature d.G)
    (he : ∀ j < n, b.G j = d.G j) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    |b.p r - d.p r| ≤ min (Real.log 2/n) (width n r) := by
  have hx := interval b hn H hb hr
  have hy := interval d hn H hd hr
  rw [upper_congr he] at hx
  exact abs_le.mpr ⟨by linarith [hx.2,hy.1], by linarith [hy.2,hx.1]⟩

theorem bulk {b : ℕ → Box} {G : ℕ → ℝ} (s : Stable b G)
    {a : ℝ → ℝ} {n : ℕ} (hn : 0 < n) (H : Transform a n) (hg : ∀ L, Curvature (b L).G)
    {r p : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hp : Tendsto (fun L => (b L).p r) atTop (𝓝 p)) :
    0 ≤ upper G n r - p ∧ upper G n r - p ≤ min (Real.log 2/n) (width n r) := by
  refine ⟨(s.interval hr hp hn).1, le_of_tendsto (hp.const_sub _) ?_⟩
  filter_upwards [s.stablePrefix n] with L he
  rw [← upper_congr he]
  exact (interval (b L) hn H (hg L) hr).2

end IsingBounds.Sharp

