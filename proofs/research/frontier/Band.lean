import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Band approximation of a centered transfer trace

An eigenvalue repeated `d` times has d mode labels. The only cardinality
used in the estimates is the number of momenta. This formalization works
with normalized eigenvalues. All asymptotic inputs and their quantifiers
appear in the statements at the end of this file.
-/

noncomputable section
open Filter Topology Asymptotics Finset Real

namespace IsingBand

abbrev Mom (n : ℕ) := Fin n × Fin n

/-- One label per centered eigenvector. A maximizer in each character sector
is chosen arbitrarily, even if all eigenvalues in that sector are small. -/
structure Spectrum (n : ℕ) where
  Mode : Type
  modes : Finset Mode
  mom : Mode → Mom n
  val : Mode → ℝ
  nonneg : ∀ i ∈ modes, 0 ≤ val i
  pick : Mom n → Mode
  pick_mem : ∀ q, pick q ∈ modes
  pick_mom : ∀ q, mom (pick q) = q
  largest : ∀ i ∈ modes, val i ≤ val (pick (mom i))

namespace Spectrum
variable {n : ℕ} (S : Spectrum n)

def trace (t : ℕ) := ∑ i ∈ S.modes, S.val i ^ t
def rho (q : Mom n) := S.val (S.pick q)
def band (t : ℕ) := ∑ q, S.rho q ^ t
def winding := log (1 + S.trace n) - log (1 + S.trace (2*n)) / 2

/-- At most one eigenvector per momentum with energy strictly below g. -/
def Sparse (g : ℝ) : Prop :=
  ∀ i ∈ S.modes, ∀ k ∈ S.modes, S.mom i = S.mom k →
    exp (-g) < S.val i → exp (-g) < S.val k → i = k

/-- A lower bound for every centered energy. -/
def Gap (g : ℝ) : Prop :=
  ∀ i ∈ S.modes, S.val i ≤ exp (-g)

open Classical in
def rest := S.modes \ univ.image S.pick

theorem pick_inj : Function.Injective S.pick :=
  Function.LeftInverse.injective S.pick_mom

open Classical in
theorem pick_count : (univ.image S.pick).card = n^2 := by
  classical
  rw [card_image_of_injective _ S.pick_inj, card_univ]
  simp [Mom, sq]

theorem rest_subset : S.rest ⊆ S.modes := by
  classical
  exact sdiff_subset

theorem trace_split (t : ℕ) :
    S.trace t - S.band t = ∑ i ∈ S.rest, S.val i ^ t := by
  classical
  have h : univ.image S.pick ⊆ S.modes := by
    intro i hi
    obtain ⟨q, _, rfl⟩ := mem_image.mp hi
    exact S.pick_mem q
  have he := sum_sdiff (f := fun i => S.val i ^ t) h
  rw [sum_image S.pick_inj.injOn] at he
  exact sub_eq_iff_eq_add.mpr he.symm

theorem trace_nonneg (t : ℕ) : 0 ≤ S.trace t :=
  sum_nonneg fun i hi => pow_nonneg (S.nonneg i hi) t

theorem rest_gap {g : ℝ} (h : S.Sparse g) :
    ∀ i ∈ S.rest, S.val i ≤ exp (-g) := by
  classical
  intro i hi
  obtain ⟨him, hout⟩ := mem_sdiff.mp hi
  by_contra! hl
  have he := h i him _ (S.pick_mem (S.mom i)) (S.pick_mom _).symm
    hl (hl.trans_le (S.largest i him))
  exact hout (mem_image.mpr ⟨S.mom i, mem_univ _, he.symm⟩)

/-- Removing the omitted modes at their long time costs a short trace,
independently of their multiplicity. -/
theorem tail_bound (I : Finset S.Mode) (hI : I ⊆ S.modes)
    {j k : ℕ} (hj : j ≤ k) {g : ℝ} (hg : ∀ i ∈ I, S.val i ≤ exp (-g)) :
    (∑ i ∈ I, S.val i ^ k) ≤ S.trace j * exp (-g * (k - (j : ℝ))) := by
  have hx : exp (-g) ^ (k-j) = exp (-g * (k - (j : ℝ))) := by
    rw [← exp_nat_mul, Nat.cast_sub hj, mul_comm]
  calc
    _ ≤ ∑ i ∈ I, S.val i ^ j * exp (-g) ^ (k-j) := by
      apply sum_le_sum
      intro i hi
      calc
        _ = S.val i ^ j * S.val i ^ (k-j) := by rw [← pow_add, Nat.add_sub_of_le hj]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (S.nonneg i (hI hi)) (hg i hi) _)
          (pow_nonneg (S.nonneg i (hI hi)) _)
    _ ≤ _ := by
      rw [← sum_mul, hx]
      exact mul_le_mul_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg hI fun i hi _ => pow_nonneg (S.nonneg i hi) j)
        (exp_pos _).le

theorem omitted {j : ℕ} (hj : j ≤ n) {g : ℝ} (hg : S.Sparse g) :
    0 ≤ S.trace n - S.band n ∧
    S.trace n - S.band n ≤ S.trace j * exp (-g * (n - (j : ℝ))) := by
  rw [S.trace_split]
  exact ⟨sum_nonneg fun i hi => pow_nonneg (S.nonneg i (S.rest_subset hi)) n,
    S.tail_bound _ S.rest_subset hj (S.rest_gap hg)⟩

end Spectrum

/-- Finite lower and upper bounds for the logarithm use only log x ≤ x-1. -/
theorem log_error {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ log (1+u) ∧ log (1+u) ≤ u ∧ u - log (1+u) ≤ u^2 := by
  have hu' : 0 < 1+u := by positivity
  have h := log_le_sub_one_of_pos (inv_pos.mpr hu')
  rw [log_inv] at h
  have h' : (1+u)⁻¹ * (1+u) = 1 := inv_mul_cancel₀ hu'.ne'
  have hx : 1 - u + u^2 ≥ (1+u)⁻¹ := by
    apply le_of_mul_le_mul_right _ hu'
    rw [h']
    nlinarith [pow_nonneg hu 3]
  exact ⟨log_nonneg (by linarith), by linarith [log_le_sub_one_of_pos hu'], by linarith⟩

/-- The clock may be any nonnegative time bounded by A log n for large n. -/
theorem clock {j : ℕ → ℕ} {A : ℝ} (hA : 0 < A)
    (hj : ∀ᶠ n in atTop, (j n : ℝ) ≤ A * log n) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in atTop, (j n : ℝ) ≤ d * n := by
  have hl := (Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (div_pos hd hA)
  filter_upwards [hj, hl] with n h le
  simp only [Function.comp_apply, id_eq, norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)] at le
  calc
    _ ≤ A * |log n| := h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hA.le)
    _ ≤ A * (d / A * n) := mul_le_mul_of_nonneg_left le hA.le
    _ = _ := by field_simp

def gain (m ε : ℝ) := min (m/3) (ε/2)

theorem gain_pos {m ε : ℝ} (hm : 0 < m) (he : 0 < ε) : 0 < gain m ε :=
  lt_min (by positivity) (by positivity)

def rate (r : ℝ) (n : ℕ) := exp (-r * n)
theorem rate_pos (r : ℝ) (n : ℕ) : 0 < rate r n := exp_pos _

theorem rate_anti {a b : ℝ} (h : a ≤ b) (n : ℕ) : rate b n ≤ rate a n :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg n))

/-- Three simultaneous approximations by the same n²-mode sum. -/
structure Bounds {n : ℕ} (S : Spectrum n) (t : ℝ) : Prop where
  tail : 0 ≤ S.trace n - S.band n
  trace : S.trace n - S.band n ≤ t
  log : |Real.log (1+S.trace n) - S.band n| ≤ t
  wind : |S.winding - S.band n| ≤ 2*t

theorem finite_bounds {n j : ℕ} {m ε : ℝ} (S : Spectrum n)
    (hm : 0 < m)
    (hj : 9 * j ≤ n) (hj' : (m+ε)*j ≤ (ε/2)*n)
    (hs : S.trace j ≤ 1) (hg : S.Gap (3*m/4)) (hr : S.Sparse (m+ε)) :
    Bounds S (rate (m + gain m ε) n) := by
  have hm' : 0 ≤ m := hm.le
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hjn : j ≤ n := by omega
  have hjr : 9 * (j : ℝ) ≤ n := by exact_mod_cast hj
  have hq := mul_le_mul_of_nonneg_left hjr hm'
  have hmn := mul_nonneg hm' hn
  have hgn := mul_le_mul_of_nonneg_right (show gain m ε ≤ m/3 from min_le_left _ _) hn
  have hge := mul_le_mul_of_nonneg_right (show gain m ε ≤ ε/2 from min_le_right _ _) hn
  obtain ⟨ht0, ht⟩ := S.omitted hjn hr
  have htail : S.trace n - S.band n ≤ rate (m+gain m ε) n := by
    refine ht.trans ((mul_le_of_le_one_left (exp_pos _).le hs).trans ?_)
    exact exp_le_exp.mpr (by linarith)
  have hlong (k : ℕ) (hk : j ≤ k) :
      S.trace k ≤ exp (-(3*m/4) * (k - (j : ℝ))) :=
    (S.tail_bound S.modes (Subset.refl _) hk hg).trans
      (mul_le_of_le_one_left (exp_pos _).le hs)
  have h1 : S.trace n ^ 2 ≤ rate (m + gain m ε) n := by
    refine (pow_le_pow_left₀ (S.trace_nonneg n) (hlong n hjn) 2).trans ?_
    rw [← exp_nat_mul]
    apply exp_le_exp.mpr
    push_cast
    linarith
  have h2 : S.trace (2*n) ≤ rate (m + gain m ε) n := by
    refine (hlong (2*n) (by omega)).trans ?_
    apply exp_le_exp.mpr
    push_cast
    linarith
  obtain ⟨_, hu, hl⟩ := log_error (S.trace_nonneg n)
  obtain ⟨hp, hv, _⟩ := log_error (S.trace_nonneg (2*n))
  refine ⟨ht0, htail, abs_sub_le_iff.mpr ?_, abs_sub_le_iff.mpr ?_⟩
  · constructor <;> linarith
  · unfold Spectrum.winding
    constructor <;> linarith [rate_pos (m + gain m ε) n]

/-- The error exponent improves m by min(m/3, ε/2). -/
theorem band_bounds {S : ∀ n, Spectrum n} {j : ℕ → ℕ} {m ε A : ℝ}
    (hm : 0 < m) (he : 0 < ε) (hA : 0 < A)
    (hj : ∀ᶠ n in atTop, (j n : ℝ) ≤ A * log n)
    (hs : ∀ᶠ n in atTop, (S n).trace (j n) ≤ 1)
    (hg : ∀ᶠ n in atTop, (S n).Gap (3*m/4))
    (hr : ∀ᶠ n in atTop, (S n).Sparse (m+ε)) :
    ∀ᶠ n in atTop, Bounds (S n) (rate (m + gain m ε) n) := by
  have hclock := clock hA hj (show (0:ℝ) < 1/9 by norm_num)
  have hclock' := clock hA hj (show 0 < (ε/2)/(m+ε) by positivity)
  filter_upwards [hs, hg, hr, hclock, hclock'] with n hsn hgn hrn ht ht'
  refine finite_bounds _ hm ?_ ?_ hsn hgn hrn
  · have hx : 9 * (j n : ℝ) ≤ n := by linarith
    exact_mod_cast hx
  · calc
      _ ≤ (m+ε) * (ε/2/(m+ε)*n) := mul_le_mul_of_nonneg_left ht' (by positivity)
      _ = _ := by field_simp

def estimate {n : ℕ} (S : Spectrum n) (cyl : ℝ) :=
  cyl - 2 * S.band n / (n : ℝ)^3

/-- Only the periodic trace identity and an additive third-rule error are
required for this last step. Winding and log trace are different observables. -/
theorem pressure_bound {n : ℕ} (hn : 0 < n) {S : Spectrum n}
    {bulk cube cyl u t : ℝ} (hb : Bounds S t)
    (htrace : (n : ℝ)^3 * (cube - cyl) = log (1 + S.trace n))
    (hthird : |(n : ℝ)^3 * (cube - bulk) - 3 * S.winding| ≤ u) :
    |estimate S cyl - bulk| ≤ (u + 7*t) / (n : ℝ)^3 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ)^3 := pow_pos hn' _
  rw [le_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul]
  have h : (estimate S cyl - bulk) * (n : ℝ)^3 =
      (n : ℝ)^3 * (cube - bulk) - log (1 + S.trace n) - 2*S.band n := by
    unfold estimate
    rw [← htrace]
    field_simp
    ring
  rw [h, abs_le]
  obtain ⟨h₁, h₂⟩ := abs_le.mp hthird
  obtain ⟨h₃, h₄⟩ := abs_le.mp hb.log
  obtain ⟨h₅, h₆⟩ := abs_le.mp hb.wind
  constructor <;> linarith

/-- The pressure error is actually bounded by an exponential divided by
volume, with an explicit admissible gain. -/
theorem band_estimator {S : ∀ n, Spectrum n} {j : ℕ → ℕ} {m ε A δ C bulk : ℝ}
    {cube cyl : ℕ → ℝ}
    (hm : 0 < m) (he : 0 < ε) (hA : 0 < A) (hd : 0 < δ) (hc : 0 ≤ C)
    (hj : ∀ᶠ n : ℕ in atTop, (j n : ℝ) ≤ A * log n)
    (hs : ∀ᶠ n : ℕ in atTop, (S n).trace (j n) ≤ 1)
    (hg : ∀ᶠ n : ℕ in atTop, (S n).Gap (3*m/4))
    (hr : ∀ᶠ n : ℕ in atTop, (S n).Sparse (m+ε))
    (htrace : ∀ᶠ n : ℕ in atTop, (n : ℝ)^3 * (cube n - cyl n) = log (1 + (S n).trace n))
    (hthird : ∀ᶠ n : ℕ in atTop, |(n : ℝ)^3 * (cube n - bulk) - 3 * (S n).winding| ≤
      C * rate (m+δ) n) :
    0 < min δ (gain m ε) ∧
    ((fun n => estimate (S n) (cyl n) - bulk) =O[atTop]
      (fun n => rate (m + min δ (gain m ε)) n / (n : ℝ)^3)) := by
  refine ⟨lt_min hd (gain_pos hm he), IsBigO.of_bound (C+7) ?_⟩
  filter_upwards [band_bounds hm he hA hj hs hg hr, htrace, hthird,
    eventually_gt_atTop 0] with n hb ht ht' hn
  simp only [norm_eq_abs, abs_of_pos (div_pos (rate_pos _ _) (by positivity : 0 < (n:ℝ)^3))]
  refine (pressure_bound hn hb ht ht').trans ?_
  rw [← mul_div_assoc, add_mul]
  exact div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left (rate_anti (add_le_add_right (min_le_left _ _) _) n) hc)
    (mul_le_mul_of_nonneg_left (rate_anti (add_le_add_right (min_le_right _ _) _) n)
      (by norm_num))) (by positivity)

section Midpoint
variable {α : Type*} {s : Finset α} {mass : α → ℝ}

/-- On a finite probability space small aggregate L¹ error gives a point
where all three densities are accurate at the same time. No independence
or lower bound on the smallest atom is used. -/
theorem common_point (hmass : ∀ i ∈ s, 0 ≤ mass i) (h1 : ∑ i ∈ s, mass i = 1)
    {f : α → ℝ} {d : ℝ} (h : ∑ i ∈ s, mass i * f i < d) :
    ∃ i ∈ s, f i < d := by
  by_contra! hc
  have h' : (∑ i ∈ s, mass i) * d ≤ ∑ i ∈ s, mass i * f i := by
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hc i hi) (hmass i hi)
  rw [h1, one_mul] at h'
  exact not_lt_of_ge h' h

/-- a,b are the two densities of the middle layer under single endpoint
conditioning. c is its density under both endpoints, and r is the ratio
of the joint endpoint probability to the product of the marginals. -/
theorem ratio_mixing (hmass : ∀ i ∈ s, 0 ≤ mass i) (h1 : ∑ i ∈ s, mass i = 1)
    {a b c : α → ℝ} {r d : ℝ} (hd : d ≤ 1/8)
    (hprod : ∀ i ∈ s, a i * b i = r * c i)
    (hmix : ∑ i ∈ s, mass i * (|a i - 1| + |b i - 1| + |c i - 1|) < d) :
    |r - 1| ≤ 4*d := by
  obtain ⟨i, hi, he⟩ := common_point hmass h1 hmix
  have ha : |a i - 1| ≤ d := by linarith [abs_nonneg (b i - 1), abs_nonneg (c i - 1)]
  have hb : |b i - 1| ≤ d := by linarith [abs_nonneg (a i - 1), abs_nonneg (c i - 1)]
  have hc : |c i - 1| ≤ d := by linarith [abs_nonneg (a i - 1), abs_nonneg (b i - 1)]
  have h0 := (abs_nonneg _).trans ha
  obtain ⟨al, au⟩ := abs_le.mp ha
  obtain ⟨bl, bu⟩ := abs_le.mp hb
  obtain ⟨cl, cu⟩ := abs_le.mp hc
  have cp : 0 < c i := by linarith
  have lower : (1-d)*(1-d) ≤ a i * b i :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have upper : a i * b i ≤ (1+d)*(1+d) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  rw [hprod i hi] at lower upper
  rw [abs_sub_le_iff]
  constructor
  · have h : r ≤ 1+4*d := by
      apply le_of_mul_le_mul_right _ cp
      refine upper.trans (le_trans ?_
        (mul_le_mul_of_nonneg_left (show 1-d ≤ c i by linarith) (show 0 ≤ 1+4*d by linarith)))
      nlinarith
    linarith
  · have h : 1-4*d ≤ r := by
      apply le_of_mul_le_mul_right _ cp
      refine le_trans (mul_le_mul_of_nonneg_left (show c i ≤ 1+d by linarith)
        (show 0 ≤ 1-4*d by linarith)) (le_trans ?_ lower)
      nlinarith
    linarith

/-- The diagonal of a normalized reversible kernel suffices for the
short-trace input. The identity hspec is the finite diagonal trace
identity with the stationary eigenvalue 1 restored. -/
theorem short_of_midpoint {n k : ℕ} (S : Spectrum n)
    (hmass : ∀ i ∈ s, 0 ≤ mass i) (h1 : ∑ i ∈ s, mass i = 1)
    {a b c : α → α → ℝ} {r : α → ℝ}
    (hprod : ∀ u ∈ s, ∀ i ∈ s, a u i * b u i = r u * c u i)
    (hmix : ∀ u ∈ s, ∑ i ∈ s, mass i *
      (|a u i - 1| + |b u i - 1| + |c u i - 1|) < 1/8)
    (hspec : 1 + S.trace (2*k) = ∑ u ∈ s, mass u * r u) :
    S.trace (2*k) ≤ 1 := by
  have h : (∑ u ∈ s, mass u * r u) ≤ (∑ u ∈ s, mass u) * 2 := by
    rw [sum_mul]
    refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (hmass u hu)
    have hh := ratio_mixing hmass h1 le_rfl (hprod u hu) (hmix u hu)
    linarith [abs_le.mp hh]
  linarith

end Midpoint

section Dispersion
variable {S : ∀ n, Spectrum n} {r : ∀ n, Mom n → ℝ} {m c C : ℝ}

def grid {n : ℕ} (ρ : Mom n → ℝ) := ∑ q, ρ q ^ n

/-- A uniform estimate of individual eigenvalues implies any fixed
slack in the centered gap, since the selected mode maximizes each sector. -/
theorem gap_of_grid {d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hr : ∀ᶠ n in atTop, ∀ q, |r n q| ≤ exp (-m))
    (he : ∀ᶠ n in atTop, ∀ q, |(S n).rho q - r n q| ≤ C * rate c n) :
    ∀ᶠ n in atTop, (S n).Gap (m - d) := by
  have hl : Tendsto (fun n : ℕ => C*rate c n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, rate, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul C
  have hp : 0 < exp (-(m-d)) - exp (-m) :=
    sub_pos.mpr (exp_lt_exp.mpr (by linarith))
  filter_upwards [hr, he, hl.eventually (gt_mem_nhds hp)] with n hrn hen hn
  intro i hi
  refine ((S n).largest i hi).trans ?_
  let q := (S n).mom i
  change (S n).rho q ≤ _
  linarith [(abs_le.mp (hen q)).2, (abs_le.mp (hrn q)).2]

theorem cube_cost (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)^3 ≤ exp (c/4*n) := by
  have hl := (Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (show 0 < c/12 by positivity)
  filter_upwards [hl, eventually_gt_atTop 0] with n h hn
  simp only [Function.comp_apply, id_eq, norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)] at h
  calc
    _ = exp (log ((n:ℝ)^3)) := (exp_log (by positivity)).symm
    _ ≤ _ := by
      rw [log_pow]
      apply exp_le_exp.mpr
      push_cast
      linarith [le_abs_self (log n)]

theorem grid_cost {n : ℕ} (hn : 1 ≤ n) (hC : 0 ≤ C)
    (hs : (n:ℝ)^3 ≤ exp (c/4*n)) :
    (n:ℝ)^2 * (C * rate c n * n * exp (-(m-c/4)) ^ (n-1)) ≤
    C * exp (m-c/4) * rate (m+c/2) n := by
  unfold rate
  rw [← exp_nat_mul, Nat.cast_sub hn, Nat.cast_one]
  calc
    _ = C * ((n:ℝ)^3 * exp (-c*n) * exp ((n - (1:ℝ)) * -(m-c/4))) := by ring
    _ ≤ C * (exp (c/4*n) * exp (-c*n) * exp ((n - (1:ℝ)) * -(m-c/4))) := by gcongr
    _ = _ := by
      rw [← exp_add, ← exp_add, mul_assoc, ← exp_add]
      congr 2
      ring

/-- Replacing all n² finite-section eigenvalues by the limiting grid
values at once, despite taking the nth power of each. -/
theorem grid_bound (hc : 0 < c) (hC : 0 ≤ C)
    (hr : ∀ᶠ n in atTop, ∀ q, |r n q| ≤ exp (-m))
    (he : ∀ᶠ n in atTop, ∀ q, |(S n).rho q - r n q| ≤ C * rate c n) :
    ∀ᶠ n in atTop, |(S n).band n - grid (r n)| ≤
      C * exp (m-c/4) * rate (m+c/2) n := by
  have hg := gap_of_grid hc (show 0 < c/4 by positivity) hr he
  filter_upwards [hg, hr, he, cube_cost hc, eventually_ge_atTop 1] with n hgn hrn hen hs hn
  unfold Spectrum.band grid
  rw [← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have bound (q : Mom n) : max |(S n).rho q| |r n q| ≤ exp (-(m-c/4)) := by
    have hx : 0 ≤ (S n).rho q := (S n).nonneg _ ((S n).pick_mem q)
    rw [abs_of_nonneg hx]
    exact max_le (hgn _ ((S n).pick_mem q)) ((hrn q).trans (exp_le_exp.mpr (by linarith)))
  calc
    _ ≤ ∑ _q : Mom n, C * rate c n * n * exp (-(m-c/4)) ^ (n-1) := by
      refine sum_le_sum fun q _ => (abs_pow_sub_pow_le _ _ _).trans ?_
      have hp := rate_pos c n
      have hh := hen q
      have hb := bound q
      gcongr
    _ = (n:ℝ)^2 * (C * rate c n * n * exp (-(m-c/4)) ^ (n-1)) := by
      simp [Finset.sum_const, nsmul_eq_mul, Mom, sq]
    _ ≤ _ := grid_cost hn hC hs

end Dispersion

section TwoMoments
/- Compare finite-section and full-space powers at two consecutive times.
The argument never divides by a Fourier transform. -/

/-- Uniformly bounded tail weight of a finite positive measure directly
gives the power remainder for its moments. -/
theorem weight_tail {α : Type*} (s : Finset α) (w f : α → ℝ)
    {B β : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ β)
    (hβ : 0 ≤ β) (hB : ∑ i ∈ s, w i ≤ B) (k : ℕ) :
    |∑ i ∈ s, w i * f i ^ k| ≤ B * β ^ k := by
  have hn := sum_nonneg (s := s) fun i hi =>
    mul_nonneg (hw i hi) (pow_nonneg (hf i hi).1 k)
  rw [abs_of_nonneg hn]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hB (pow_nonneg hβ k))
  rw [sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hf i hi).1 (hf i hi).2 k) (hw i hi)

/-- Compare two dominant atoms via a cross difference of adjacent moments.
Their weights need not agree, or even be close. -/
theorem atom_compare {x y u v D : ℝ} {k : ℕ}
    (hx : 0 ≤ x) (hy : |y| ≤ 1) (hu : 0 ≤ u)
    (h : |u*x^k - v*y^k| ≤ D) (h' : |u*x^(k+1) - v*y^(k+1)| ≤ D) :
    |x-y| * (u*x^k) ≤ 2*D := by
  have ht : |y * (u*x^k - v*y^k)| ≤ D := by
    rw [abs_mul]
    exact (mul_le_mul hy h (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have he : (x-y) * (u*x^k) =
      u*x^(k+1) - v*y^(k+1) - y*(u*x^k - v*y^k) := by rw [pow_succ, pow_succ]; ring
  rw [← abs_of_nonneg (mul_nonneg hu (pow_nonneg hx k)), ← abs_mul, he]
  exact (abs_sub _ _).trans (by linarith)

theorem moment_compare {F G : ℕ → ℝ} {x y u v B D β : ℝ} {k : ℕ}
    (hx : 0 ≤ x) (hy : |y| ≤ 1) (hu : 0 ≤ u)
    (hB : 0 ≤ B) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hF : ∀ t, |F t - u*x^t| ≤ B*β^t)
    (hG : ∀ t, |G t - v*y^t| ≤ B*β^t)
    (hc : ∀ t ≤ k+1, |F t - G t| ≤ D) :
    |x-y| * (u*x^k) ≤ 4*B*β^k + 2*D := by
  have h (t : ℕ) (ht : k ≤ t) (ht' : t ≤ k+1) :
      |u*x^t - v*y^t| ≤ 2*B*β^k + D := by
    have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb hb' ht) hB
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hF t)
    obtain ⟨h₃,h₄⟩ := abs_le.mp (hG t)
    obtain ⟨h₅,h₆⟩ := abs_le.mp (hc t ht')
    rw [abs_le]
    constructor <;> linarith
  exact (atom_compare hx hy hu (h _ le_rfl (by omega))
    (h _ (by omega) le_rfl)).trans_eq (by ring)

/-- The finite-time local comparison survives division by the leading
atom. k scales proportionally to n with sufficiently small slope. -/
theorem atom_grid {x y u B D β d c L γ a : ℝ} {k n : ℕ}
    (ha : 0 < a) (hu : a ≤ u) (hx : exp (-L) ≤ x)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hd : 0 < d)
    (hb : 0 ≤ β) (hbx : β ≤ x*exp (-d))
    (hk : γ*n ≤ (k:ℝ)) (hL : L*k ≤ c/2*n)
    (hc : |x-y| * (u*x^k) ≤ 4*B*β^k + 2*(D*rate c n)) :
    |x-y| ≤ (4*B+2*D)/a * rate (min (d*γ) (c/2)) n := by
  have hx' := (exp_pos _).trans_le hx
  have h₁ : β^k ≤ x^k * rate (min (d*γ) (c/2)) n := by
    refine (pow_le_pow_left₀ hb hbx k).trans ?_
    rw [mul_pow, ← exp_nat_mul]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx'.le k)
    apply exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left hk hd.le,
      mul_le_mul_of_nonneg_right (min_le_left (d*γ) (c/2)) (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have h₂ : rate c n ≤ x^k * rate (min (d*γ) (c/2)) n := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (exp_pos _).le hx k) (rate_pos _ _).le)
    unfold rate
    rw [← exp_nat_mul, ← exp_add]
    apply exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_right (min_le_right (d*γ) (c/2))
      (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  apply le_of_mul_le_mul_right _ (mul_pos ha (pow_pos hx' k))
  calc
    _ ≤ |x-y| * (u*x^k) := by gcongr
    _ ≤ _ := hc
    _ ≤ 4*B*(x^k * rate (min (d*γ) (c/2)) n) +
        2*(D*(x^k * rate (min (d*γ) (c/2)) n)) := by gcongr
    _ = _ := by field_simp

end TwoMoments

section Perturbation

/- The perturbation need not be self-adjoint in this norm. The singleton
projection is contractive in the coefficient norm. Each of its momentum
sectors lies in a single complex line. -/
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    {A P : E →ₗ[ℂ] E} {ℓ η : ℝ}

structure Perturbs (A P : E →ₗ[ℂ] E) (ℓ η : ℝ) : Prop where
  nonneg : 0 ≤ η
  idem : ∀ x, P (P x) = P x
  contract : ∀ x, ‖P x‖ ≤ ‖x‖
  approx : ∀ x, ‖A x - ℓ • P x‖ ≤ η * ‖x‖

/-- A large eigenvector retains at least half its norm under P. -/
theorem visible (H : Perturbs A P ℓ η) {y : E} {μ : ℝ}
    (hy : A y = μ • y) (hμ : 4*η < μ) : ‖y‖ ≤ 2*‖P y‖ := by
  have hm : 0 < μ := by linarith [H.nonneg]
  have h := norm_sub_le_of_le (H.approx y)
    ((H.contract _).trans (H.approx y))
  rw [P.map_sub, P.map_smul_of_tower, H.idem, sub_sub_sub_cancel_right,
    hy, P.map_smul_of_tower, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hm] at h
  have h' : 2 * ‖y - P y‖ ≤ ‖y‖ := by
    apply le_of_mul_le_mul_left _ hm
    linarith [mul_le_mul_of_nonneg_right hμ.le (norm_nonneg y)]
  linarith [norm_sub_norm_le y (P y)]

/-- A large eigenvalue lies in the explicit 2η-neighborhood of ℓ.
This localization is uniform in the number of other modes. -/
theorem located (H : Perturbs A P ℓ η) {y : E} {μ : ℝ}
    (hy : A y = μ • y) (h0 : y ≠ 0) (hμ : 4*η < μ) :
    |μ - ℓ| ≤ 2*η := by
  have hv := visible H hy hμ
  have hp : 0 < ‖P y‖ := by linarith [norm_pos_iff.mpr h0]
  have h := (H.contract _).trans (H.approx y)
  rw [P.map_sub, P.map_smul_of_tower, H.idem, hy, P.map_smul_of_tower,
    ← sub_smul, norm_smul, Real.norm_eq_abs] at h
  apply le_of_mul_le_mul_right _ hp
  linarith [mul_le_mul_of_nonneg_left hv H.nonneg]

/-- Distinct large modes cannot have identical singleton projections,
even when their eigenvalues differ. -/
theorem projection_injective (H : Perturbs A P ℓ η) {x y : E} {a b : ℝ}
    (hx : A x = a • x) (hy : A y = b • y) (ha : 4*η < a) (hb : 4*η < b)
    (hp : P x = P y) : x = y := by
  have hax : 0 < a := by linarith [H.nonneg]
  have hw := H.approx (x-y)
  rw [P.map_sub, hp, sub_self, smul_zero, sub_zero] at hw
  have hr := (H.contract _).trans hw
  rw [A.map_sub, hx, hy, P.map_sub, P.map_smul_of_tower,
    P.map_smul_of_tower, hp, ← sub_smul, norm_smul, Real.norm_eq_abs] at hr
  have ht : ‖(a-b) • y‖ ≤ 2 * (η*‖x-y‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_left (visible H hy hb) (abs_nonneg (a-b))]
  have hl := norm_sub_le_of_le hw ht
  rw [A.map_sub, hx, hy, sub_smul, sub_sub_sub_cancel_right,
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hax] at hl
  by_contra hne
  have hw' : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hi : 3*η < a := by linarith [H.nonneg]
  linarith [mul_lt_mul_of_pos_right hi hw']

/-- An operator estimate and the one-dimensional singleton line at each
momentum imply the spectral hypothesis of the band estimator. No
diagonalizability, Riesz projection, or eigenvalue simplicity is assumed
in the perturbation argument. The labeled vectors may include repeated
eigenvalues, but must be pairwise nonproportional. -/
theorem large_modes_unique {n : ℕ} (S : Spectrum n)
    (H : Perturbs A P ℓ η)
    (v : S.Mode → E) (u : Mom n → E)
    (hne : ∀ i ∈ S.modes, v i ≠ 0)
    (hpair : ∀ i ∈ S.modes, ∀ k ∈ S.modes, ∀ z : ℂ, v i = z • v k → i = k)
    (heig : ∀ i ∈ S.modes, A (v i) = S.val i • v i)
    (hline : ∀ i ∈ S.modes, ∃ c : ℂ, P (v i) = c • u (S.mom i)) :
    ∀ i ∈ S.modes, ∀ k ∈ S.modes, S.mom i = S.mom k →
      4*η < S.val i → 4*η < S.val k → i = k := by
  intro i hi k hk hq ah bh
  obtain ⟨c, hc⟩ := hline i hi
  obtain ⟨d, hd⟩ := hline k hk
  have hd0 : d ≠ 0 := by
    intro he
    have hv := visible H (heig k hk) bh
    rw [hd, he, zero_smul, norm_zero] at hv
    linarith [norm_pos_iff.mpr (hne k hk)]
  have hp : P (v i) = P ((c/d) • v k) := by
    rw [P.map_smul, hc, hd, hq, ← mul_smul, div_mul_cancel₀ c hd0]
  have hy : A ((c/d) • v k) = S.val k • ((c/d) • v k) := by
    rw [A.map_smul, heig k hk, smul_comm]
  exact hpair i hi k hk (c/d) (projection_injective H (heig i hi) hy ah bh hp)

theorem sparse_of_perturbation {n : ℕ} (S : Spectrum n)
    (H : Perturbs A P ℓ η) {g : ℝ} (hη : 4*η ≤ exp (-g))
    (v : S.Mode → E) (u : Mom n → E)
    (hne : ∀ i ∈ S.modes, v i ≠ 0)
    (hpair : ∀ i ∈ S.modes, ∀ k ∈ S.modes, ∀ z : ℂ, v i = z • v k → i = k)
    (heig : ∀ i ∈ S.modes, A (v i) = S.val i • v i)
    (hline : ∀ i ∈ S.modes, ∃ c : ℂ, P (v i) = c • u (S.mom i)) :
    S.Sparse g :=
  fun i hi k hk hq ai ak => large_modes_unique S H v u hne hpair heig hline
    i hi k hk hq (hη.trans_lt ai) (hη.trans_lt ak)

/-- A forward invariant cone supplies existence of a high mode. -/
theorem cone_step (H : Perturbs A P ℓ η) (hl : 6*η < ℓ)
    {x : E} (hx : ‖x‖ ≤ 2*‖P x‖) :
    ‖A x‖ ≤ 2*‖P (A x)‖ ∧ (ℓ-2*η) * ‖P x‖ ≤ ‖P (A x)‖ := by
  have h0 : 0 < ℓ := by linarith [H.nonneg]
  have hh := (H.contract _).trans (H.approx x)
  rw [P.map_sub, P.map_smul_of_tower, H.idem] at hh
  have ha := (norm_sub_norm_le _ _).trans (H.approx x)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0] at ha
  rw [norm_sub_rev] at hh
  have hb := (norm_sub_norm_le _ _).trans hh
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0] at hb
  have hc := mul_le_mul_of_nonneg_left hx H.nonneg
  have hd := mul_le_mul_of_nonneg_right hl.le (norm_nonneg (P x))
  constructor <;> linarith

/-- The orbit of a nonzero singleton cannot be expanded using only
modes strictly below ℓ−2η. The comparison tolerates an arbitrary finite
constant, so there is no conditioning hypothesis on the eigenbasis. -/
theorem orbit_lower (H : Perturbs A P ℓ η) (hl : 6*η < ℓ)
    (f : ℕ → E) (hf : ∀ k, f (k+1) = A (f k))
    (hu : ‖f 0‖ ≤ 2*‖P (f 0)‖) (h0 : f 0 ≠ 0)
    {M C : ℝ} (hm : 0 ≤ M) (hb : ∀ k, ‖f k‖ ≤ M^k*C) :
    ℓ-2*η ≤ M := by
  have ha : 0 < ℓ - 2*η := by linarith [H.nonneg]
  have hh (k : ℕ) : ‖f k‖ ≤ 2*‖P (f k)‖ ∧
      (ℓ-2*η)^k * ‖P (f 0)‖ ≤ ‖P (f k)‖ := by
    induction k with
    | zero =>
      rw [pow_zero, one_mul]
      exact ⟨hu, le_rfl⟩
    | succ k ih =>
      obtain ⟨h, h'⟩ := cone_step H hl ih.1
      rw [hf k, pow_succ', mul_assoc]
      exact ⟨h, (mul_le_mul_of_nonneg_left ih.2 ha.le).trans h'⟩
  by_contra! hlt
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hm ha.le) ((div_lt_one ha).mpr hlt)).mul_const C
  rw [zero_mul] at hz
  have hp : 0 < ‖P (f 0)‖ := by linarith [norm_pos_iff.mpr h0]
  obtain ⟨k, hk⟩ := (hz.eventually (gt_mem_nhds hp)).exists
  change (M/(ℓ-2*η))^k*C < ‖P (f 0)‖ at hk
  rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (pow_pos ha k), mul_comm ‖P (f 0)‖] at hk
  exact not_lt_of_ge ((hh k).2.trans ((H.contract _).trans (hb k))) hk

/-- A singleton has a finite expansion in its character sector. Its
coefficients and the cardinality of the sector need no uniform bounds. -/
theorem sector_lower {n : ℕ} (S : Spectrum n) (H : Perturbs A P ℓ η)
    (hl : 6*η < ℓ) (q : Mom n) {u : E} (hu : P u = u) (h0 : u ≠ 0)
    (v : S.Mode → E) (heig : ∀ i ∈ S.modes, A (v i) = S.val i • v i)
    (coeff : S.Mode → ℂ)
    (hexp : u = ∑ i ∈ S.modes with S.mom i = q, coeff i • v i) :
    ℓ-2*η ≤ S.rho q := by
  let I := S.modes.filter (fun i => S.mom i = q)
  let w : S.Mode → E := fun i => coeff i • v i
  let f : ℕ → E := fun k => ∑ i ∈ I, (S.val i)^k • w i
  have hf (k : ℕ) : f (k+1) = A (f k) := by
    unfold f
    rw [map_sum]
    apply sum_congr rfl
    intro i hi
    have hi' : i ∈ S.modes := (mem_filter.mp hi).1
    unfold w
    rw [A.map_smul_of_tower, A.map_smul, heig i hi', smul_comm (coeff i) (S.val i),
      pow_succ, mul_smul]
  have hf0 : f 0 = u := by simpa [f, I, w] using hexp.symm
  refine orbit_lower H hl f hf (by rw [hf0, hu]; linarith [norm_nonneg u]) (by rw [hf0]; exact h0)
    (S.nonneg _ (S.pick_mem q)) (C := ∑ i ∈ I, ‖w i‖) ?_
  intro k
  unfold f
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i hi
  obtain ⟨hi', hq⟩ := mem_filter.mp hi
  have hi0 := S.nonneg i hi'
  have hmax := S.largest i hi'
  rw [hq] at hmax
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hi0 _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hi0 hmax k) (norm_nonneg _)

/-- One eigenvalue per momentum lies within 2η of ℓ. All other centered
modes lie at or below 4η. No small complex contour or resolvent integral
is needed for this conclusion. -/
theorem separated_band {n : ℕ} (S : Spectrum n)
    (H : Perturbs A P ℓ η) (hl : 6*η < ℓ)
    (v : S.Mode → E) (u : Mom n → E)
    (hne : ∀ i ∈ S.modes, v i ≠ 0)
    (hpair : ∀ i ∈ S.modes, ∀ k ∈ S.modes, ∀ z : ℂ, v i = z • v k → i = k)
    (heig : ∀ i ∈ S.modes, A (v i) = S.val i • v i)
    (hline : ∀ i ∈ S.modes, ∃ c : ℂ, P (v i) = c • u (S.mom i))
    (hu : ∀ q, P (u q) = u q) (hu0 : ∀ q, u q ≠ 0)
    (hexp : ∀ q, ∃ coeff : S.Mode → ℂ,
      u q = ∑ i ∈ S.modes with S.mom i = q, coeff i • v i) :
    (∀ q, |S.rho q - ℓ| ≤ 2*η) ∧ (∀ i ∈ S.rest, S.val i ≤ 4*η) := by
  have high (q : Mom n) : 4*η < S.rho q := by
    obtain ⟨c, hc⟩ := hexp q
    exact lt_of_lt_of_le (by linarith) (sector_lower S H hl q (hu q) (hu0 q) v heig c hc)
  constructor
  · exact fun q => located H (heig _ (S.pick_mem q)) (hne _ (S.pick_mem q)) (high q)
  · classical
    intro i hi
    obtain ⟨him, hout⟩ := mem_sdiff.mp hi
    by_contra! hi'
    have he := large_modes_unique S H v u hne hpair heig hline i him _
      (S.pick_mem (S.mom i)) (S.pick_mom _).symm hi' (high _)
    exact hout (mem_image.mpr ⟨S.mom i, mem_univ _, he.symm⟩)

/-- On a forward orbit whose growth rate is below ℓ−2η, the singleton
part of the initial vector has small norm. -/
theorem low_orbit (H : Perturbs A P ℓ η) (hl : 6*η < ℓ)
    (f : ℕ → E) (hf : ∀ k, f (k+1) = A (f k))
    {M C : ℝ} (hm : 0 ≤ M) (hm' : M < ℓ-2*η)
    (hb : ∀ k, ‖f k‖ ≤ M^k*C) :
    ℓ * ‖P (f 0)‖ ≤ 3*η * ‖f 0‖ := by
  have h0 : 0 < ℓ := by linarith [H.nonneg]
  by_contra! ht
  have hh := (H.contract _).trans (H.approx (f 0))
  rw [P.map_sub, P.map_smul_of_tower, H.idem, norm_sub_rev] at hh
  have hp := (norm_sub_norm_le _ _).trans hh
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0] at hp
  have ha := (norm_sub_norm_le _ _).trans (H.approx (f 0))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0] at ha
  have hcone : ‖f (0+1)‖ ≤ 2*‖P (f (0+1))‖ := by rw [hf]; linarith
  have hh0 : f (0+1) ≠ 0 := by
    rw [hf]
    apply norm_pos_iff.mp
    linarith [H.contract (A (f 0)), mul_nonneg H.nonneg (norm_nonneg (f 0))]
  apply not_le_of_gt hm'
  refine orbit_lower H hl (fun k => f (k+1)) (fun k => hf (k+1)) hcone hh0
    hm (C := M*C) ?_
  intro k
  simpa only [pow_succ, mul_assoc] using hb (k+1)

/-- If a vector is outside the invariant cone, its preimage is also
outside it. The forward map contracts by a factor at most 4η there. -/
theorem outside_cone (H : Perturbs A P ℓ η) (hl : 6*η < ℓ)
    (x : E) (hx : 2*‖P (A x)‖ < ‖A x‖) :
    2*‖P x‖ < ‖x‖ ∧ ‖A x‖ ≤ 4*η*‖x‖ := by
  have hh := norm_sub_le_of_le (H.approx x)
    ((H.contract _).trans (H.approx x))
  rw [P.map_sub, P.map_smul_of_tower, H.idem, sub_sub_sub_cancel_right] at hh
  refine ⟨lt_of_not_ge fun h => not_le_of_gt hx (cone_step H hl h).1, ?_⟩
  linarith [norm_sub_norm_le (A x) (P (A x))]

/-- Backward orbits of band modes must start in the invariant cone. -/
theorem backward_cone (H : Perturbs A P ℓ η) (hl : 6*η < ℓ)
    (f : ℕ → E) (hf : ∀ k, f k = A (f (k+1)))
    {M C : ℝ} (hm : 0 ≤ M) (hm' : 4*η*M < 1)
    (hb : ∀ k, ‖f k‖ ≤ M^k*C) :
    ‖f 0‖ ≤ 2*‖P (f 0)‖ := by
  by_contra! hx
  have hh (k : ℕ) : 2*‖P (f k)‖ < ‖f k‖ ∧ ‖f 0‖ ≤ (4*η)^k*‖f k‖ := by
    induction k with
    | zero => exact ⟨hx, by simp⟩
    | succ k ih =>
      have hh' := ih.1
      rw [hf k] at hh'
      obtain ⟨h₁,h₂⟩ := outside_cone H hl _ hh'
      rw [pow_succ, mul_assoc]
      exact ⟨h₁, ih.2.trans (mul_le_mul_of_nonneg_left
        ((congrArg norm (hf k)).le.trans h₂) (pow_nonneg (by linarith [H.nonneg]) _))⟩
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg (show 0 ≤ 4*η by linarith [H.nonneg]) hm) hm').mul_const C
  rw [zero_mul] at hz
  have hp : 0 < ‖f 0‖ := by linarith [norm_nonneg (P (f 0))]
  obtain ⟨k, hk⟩ := (hz.eventually (gt_mem_nhds hp)).exists
  change (4*η*M)^k*C < ‖f 0‖ at hk
  rw [mul_pow, mul_assoc] at hk
  exact not_lt_of_ge ((hh k).2.trans (mul_le_mul_of_nonneg_left (hb k)
    (pow_nonneg (by linarith [H.nonneg]) _))) hk

theorem high_orbit (H : Perturbs A P ℓ η) (hl : 6*η < ℓ)
    (f : ℕ → E) (hf : ∀ k, f k = A (f (k+1)))
    {M C : ℝ} (hm : 0 ≤ M) (hm' : 4*η*M < 1)
    (hb : ∀ k, ‖f k‖ ≤ M^k*C) :
    ℓ * ‖f 0 - P (f 0)‖ ≤ 6*η * ‖f 0‖ := by
  have h0 : 0 < ℓ := by linarith [H.nonneg]
  have hc : ‖f 1‖ ≤ 2*‖P (f 1)‖ := by
    refine backward_cone H hl (fun k => f (k+1)) (fun k => hf (k+1))
      hm hm' (C := M*C) ?_
    intro k
    simpa only [pow_succ, mul_assoc] using hb (k+1)
  have hh := (H.contract _).trans (H.approx (f 1))
  rw [P.map_sub, P.map_smul_of_tower, H.idem, norm_sub_rev] at hh
  have hp := (norm_sub_norm_le _ _).trans hh
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0, ← hf 0] at hp
  have hh' : ℓ * ‖f 1‖ ≤ 3*‖f 0‖ := by
    linarith [mul_le_mul_of_nonneg_left hc h0.le, H.contract (f 0),
      mul_le_mul_of_nonneg_right hl.le (norm_nonneg (f 1))]
  have h := norm_sub_le_of_le (H.approx (f 1))
    ((H.contract _).trans (H.approx (f 1)))
  rw [P.map_sub, P.map_smul_of_tower, H.idem, sub_sub_sub_cancel_right, ← hf 0] at h
  linarith [mul_le_mul_of_nonneg_left h h0.le, mul_le_mul_of_nonneg_left hh' H.nonneg]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem power_envelope {ι : Type*} (s : Finset ι) (v : ι → E)
    (a : ι → ℝ) {M : ℝ} (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ M) (k : ℕ) :
    ‖∑ i ∈ s, a i ^ k • v i‖ ≤ M^k * ∑ i ∈ s, ‖v i‖ := by
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i hi
  obtain ⟨h0, h1⟩ := ha i hi
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 k)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 k) (norm_nonneg _)

/-- For any linear combination of low modes, its singleton part is small.
The coefficients are already absorbed into v i. -/
theorem low_sum {ι : Type*} (H : Perturbs A P ℓ η) (hl : 6*η < ℓ)
    (s : Finset ι) (v : ι → E) (a : ι → ℝ)
    (hv : ∀ i ∈ s, A (v i) = a i • v i)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 4*η) :
    ℓ * ‖P (∑ i ∈ s, v i)‖ ≤ 3*η * ‖∑ i ∈ s, v i‖ := by
  let f : ℕ → E := fun k => ∑ i ∈ s, a i ^ k • v i
  have hf (k : ℕ) : f (k+1) = A (f k) := by
    unfold f
    rw [map_sum]
    apply sum_congr rfl
    intro i hi
    rw [A.map_smul_of_tower, hv i hi, pow_succ, mul_smul]
  have hh := low_orbit H hl f hf (by linarith [H.nonneg] : 0 ≤ 4*η)
    (by linarith) (power_envelope s v a ha)
  simpa only [f, pow_zero, one_smul] using hh

/-- Any linear combination of large modes, regardless of momentum. -/
theorem high_sum {ι : Type*} (H : Perturbs A P ℓ η) (hl : 6*η < ℓ)
    (s : Finset ι) (v : ι → E) (a : ι → ℝ)
    (hv : ∀ i ∈ s, A (v i) = a i • v i)
    (ha : ∀ i ∈ s, ℓ-2*η ≤ a i) :
    ℓ * ‖(∑ i ∈ s, v i) - P (∑ i ∈ s, v i)‖ ≤ 6*η * ‖∑ i ∈ s, v i‖ := by
  have ht : 0 < ℓ-2*η := by linarith [H.nonneg]
  let f : ℕ → E := fun k => ∑ i ∈ s, (a i)⁻¹ ^ k • v i
  have hf (k : ℕ) : f k = A (f (k+1)) := by
    unfold f
    rw [map_sum]
    apply sum_congr rfl
    intro i hi
    have hi' : 0 < a i := ht.trans_le (ha i hi)
    rw [A.map_smul_of_tower, hv i hi, pow_succ, ← mul_smul,
      mul_assoc, inv_mul_cancel₀ hi'.ne', mul_one]
  have hm : 4*η*(ℓ-2*η)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one ht]
    linarith
  have hb : ∀ i ∈ s, 0 ≤ (a i)⁻¹ ∧ (a i)⁻¹ ≤ (ℓ-2*η)⁻¹ :=
    fun i hi => ⟨(inv_pos.mpr (ht.trans_le (ha i hi))).le, by simpa only [one_div] using one_div_le_one_div_of_le ht (ha i hi)⟩
  have hh := high_orbit H hl f hf (inv_pos.mpr ht).le hm
    (power_envelope s v (fun i => (a i)⁻¹) hb)
  simpa only [f, pow_zero, one_smul] using hh

/-- A norm estimate for the difference of the full band and singleton
projections, with no spectral contour and no dependence on section area.
Write x as the sum of weighted eigenvectors in low and high labels.
Their norms need not be uniformly bounded. -/
theorem projection_bound {ι : Type*} (H : Perturbs A P ℓ η) (hl : 18*η < ℓ)
    (lo hi : Finset ι) (v : ι → E) (a : ι → ℝ)
    (hv : ∀ i, i ∈ lo ∨ i ∈ hi → A (v i) = a i • v i)
    (ha : ∀ i ∈ lo, 0 ≤ a i ∧ a i ≤ 4*η)
    (hb : ∀ i ∈ hi, ℓ-2*η ≤ a i)
    {x : E} (hx : x = (∑ i ∈ lo, v i) + ∑ i ∈ hi, v i) :
    ‖(∑ i ∈ hi, v i) - P x‖ ≤ (24*η/ℓ) * ‖x‖ := by
  have hl' : 6*η < ℓ := by linarith [H.nonneg]
  have h0 : 0 < ℓ := by linarith [H.nonneg]
  let y := ∑ i ∈ hi, v i
  let z := ∑ i ∈ lo, v i
  have hlo : ℓ * ‖P z‖ ≤ 3*η * ‖z‖ :=
    low_sum H hl' lo v a (fun i hi => hv i (.inl hi)) ha
  have hhi : ℓ * ‖y - P y‖ ≤ 6*η * ‖y‖ :=
    high_sum H hl' hi v a (fun i hi => hv i (.inr hi)) hb
  have hy : ‖y‖ ≤ ‖y - P x‖ + ‖x‖ := by
    linarith [norm_sub_norm_le y (P x), H.contract x]
  have hz : ‖z‖ ≤ ‖x‖ + ‖y‖ := by
    have he : x - y = z := by rw [hx]; exact add_sub_cancel_right z y
    exact he ▸ norm_sub_le x y
  have he : y - P x = (y - P y) - P z := by
    change x = z + y at hx
    rw [hx, P.map_add, add_comm (P z), sub_add_eq_sub_sub]
  have hsub := norm_sub_le (y-P y) (P z)
  rw [← he] at hsub
  change ‖y - P x‖ ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ h0]
  linarith [mul_le_mul_of_nonneg_left hsub h0.le,
    mul_le_mul_of_nonneg_left hy H.nonneg, mul_le_mul_of_nonneg_left hz H.nonneg,
    mul_le_mul_of_nonneg_right hl.le (norm_nonneg (y - P x))]

end Perturbation

/-- This is the conclusion of the finite perturbation argument at fixed n. -/
def Separated {n : ℕ} (S : Spectrum n) (ℓ η : ℝ) : Prop :=
  (∀ q, |S.rho q - ℓ| ≤ 2*η) ∧ (∀ i ∈ S.rest, S.val i ≤ 4*η)

theorem sparse_of_separated {n : ℕ} {S : Spectrum n} {ℓ η g : ℝ}
    (hs : Separated S ℓ η) (h : 4*η ≤ exp (-g)) : S.Sparse g := by
  classical
  have pick (i : S.Mode) (hi : i ∈ S.modes) (ha : exp (-g) < S.val i) :
      S.pick (S.mom i) = i := by
    have ht : i ∈ univ.image S.pick := by
      by_contra hn
      exact not_lt_of_ge ((hs.2 i (mem_sdiff.mpr ⟨hi, hn⟩)).trans h) ha
    obtain ⟨q, _, rfl⟩ := mem_image.mp ht
    rw [S.pick_mom]
  intro i hi k hk hq ai ak
  exact ((pick i hi ai).symm.trans (congrArg S.pick hq)).trans (pick k hk ak)

/-- No quantitative relation of the perturbation scale to the infinite
volume mass has to be postulated. Arbitrarily small slack in the centered
gap, together with existence of the band, forces 4η below exp(-m). -/
theorem spectral_margin {S : ∀ n, Spectrum n} {ℓ η m : ℝ} (hl : 6*η < ℓ)
    (hsep : ∀ᶠ n in atTop, Separated (S n) ℓ η)
    (hgap : ∀ d : ℝ, 0 < d → ∀ᶠ n in atTop, (S n).Gap (m-d)) :
    ∃ ε : ℝ, 0 < ε ∧ 4*η < exp (-(m+ε)) := by
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  have ht : Tendsto (fun d : ℝ => exp (-(m-d))) (𝓝[>] 0) (𝓝 (exp (-m))) := by
    have hh := (Real.continuous_exp.comp
      ((continuous_const (y := m)).sub continuous_id).neg).tendsto 0
    simpa only [Function.comp_def, Pi.neg_apply, Pi.sub_apply, id_eq, sub_zero] using hh.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hb : ℓ-2*η ≤ exp (-m) := by
    apply ge_of_tendsto ht
    filter_upwards [hpos] with d hd
    obtain ⟨n, ⟨ha, hg⟩, hn⟩ :=
      ((hsep.and (hgap d hd)).and (eventually_gt_atTop 0)).exists
    let q : Mom n := (⟨0, hn⟩, ⟨0, hn⟩)
    have hu : (S n).rho q ≤ exp (-(m-d)) := hg _ ((S n).pick_mem q)
    linarith [(abs_le.mp (ha.1 q)).1]
  have ht' : Tendsto (fun d : ℝ => exp (-(m+d))) (𝓝[>] 0) (𝓝 (exp (-m))) := by
    have hh := (Real.continuous_exp.comp
      ((continuous_const (y := m)).add continuous_id).neg).tendsto 0
    simpa only [Function.comp_def, Pi.neg_apply, Pi.add_apply, id_eq, add_zero] using hh.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  exact (hpos.and (ht'.eventually (lt_mem_nhds (show 4*η < exp (-m) by linarith)))).exists

/-- Full perturbative interface. The gap input is one-sided and can
alternatively be obtained from gap_of_grid above. -/
theorem estimator_of_separation {S : ∀ n, Spectrum n} {j : ℕ → ℕ}
    {m ℓ η A δ C bulk : ℝ} {cube cyl : ℕ → ℝ}
    (hm : 0 < m) (hl : 6*η < ℓ) (hA : 0 < A) (hd : 0 < δ) (hc : 0 ≤ C)
    (hj : ∀ᶠ n : ℕ in atTop, (j n : ℝ) ≤ A * log n)
    (hs : ∀ᶠ n in atTop, (S n).trace (j n) ≤ 1)
    (hgap : ∀ d : ℝ, 0 < d → ∀ᶠ n in atTop, (S n).Gap (m-d))
    (hsep : ∀ᶠ n in atTop, Separated (S n) ℓ η)
    (htrace : ∀ᶠ n : ℕ in atTop, (n : ℝ)^3 * (cube n - cyl n) = log (1 + (S n).trace n))
    (hthird : ∀ᶠ n : ℕ in atTop, |(n : ℝ)^3 * (cube n - bulk) - 3 * (S n).winding| ≤
      C * rate (m+δ) n) :
    ∃ Δ : ℝ, 0 < Δ ∧ ((fun n => estimate (S n) (cyl n) - bulk) =O[atTop]
      (fun n => rate (m + Δ) n / (n : ℝ)^3)) := by
  obtain ⟨ε, he, hη⟩ := spectral_margin hl hsep hgap
  have hg := hgap (m/4) (by positivity)
  rw [show m-m/4 = 3*m/4 by ring] at hg
  exact ⟨_, band_estimator hm he hA hd hc hj hs hg
    (hsep.mono fun _ h => sparse_of_separated h hη.le) htrace hthird⟩

end IsingBand

#print axioms IsingBand.Spectrum.pick_inj
#print axioms IsingBand.Spectrum.pick_count
#print axioms IsingBand.Spectrum.rest_subset
#print axioms IsingBand.Spectrum.trace_split
#print axioms IsingBand.Spectrum.trace_nonneg
#print axioms IsingBand.Spectrum.rest_gap
#print axioms IsingBand.Spectrum.tail_bound
#print axioms IsingBand.Spectrum.omitted
#print axioms IsingBand.log_error
#print axioms IsingBand.clock
#print axioms IsingBand.gain_pos
#print axioms IsingBand.rate_pos
#print axioms IsingBand.rate_anti
#print axioms IsingBand.finite_bounds
#print axioms IsingBand.band_bounds
#print axioms IsingBand.pressure_bound
#print axioms IsingBand.band_estimator
#print axioms IsingBand.common_point
#print axioms IsingBand.ratio_mixing
#print axioms IsingBand.short_of_midpoint
#print axioms IsingBand.gap_of_grid
#print axioms IsingBand.cube_cost
#print axioms IsingBand.grid_cost
#print axioms IsingBand.grid_bound
#print axioms IsingBand.weight_tail
#print axioms IsingBand.atom_compare
#print axioms IsingBand.moment_compare
#print axioms IsingBand.atom_grid
#print axioms IsingBand.visible
#print axioms IsingBand.located
#print axioms IsingBand.projection_injective
#print axioms IsingBand.large_modes_unique
#print axioms IsingBand.sparse_of_perturbation
#print axioms IsingBand.cone_step
#print axioms IsingBand.orbit_lower
#print axioms IsingBand.sector_lower
#print axioms IsingBand.separated_band
#print axioms IsingBand.low_orbit
#print axioms IsingBand.outside_cone
#print axioms IsingBand.backward_cone
#print axioms IsingBand.high_orbit
#print axioms IsingBand.power_envelope
#print axioms IsingBand.low_sum
#print axioms IsingBand.high_sum
#print axioms IsingBand.projection_bound
#print axioms IsingBand.sparse_of_separated
#print axioms IsingBand.spectral_margin
#print axioms IsingBand.estimator_of_separation
