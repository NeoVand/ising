import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From normalized transfer spectra to a bulk pressure interval

These arguments take the spectral estimates as hypotheses. There is no hypothesis
about convergence of the critical excess free energy.
-/

open Filter Topology Finset
noncomputable section
namespace IsingCritical

variable {ι : Type*} [Fintype ι]

/-- The normalized pressure decrement on doubling one axis.
For a transfer spectrum with Perron eigenvalue λ₀ use xᵢ = (λᵢ/λ₀)^n. -/
def traceDrop (x : ι → ℝ) : ℝ :=
  Real.log (∑ i, x i) - Real.log (∑ i, x i ^ 2) / 2

/-- A ground state and one slow mode suffice for a positive lower bound. -/
theorem trace_bounds {x : ι → ℝ} {g j : ι} {κ M : ℝ}
    (hx : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1)
    (hg : x g = 1) (hgj : g ≠ j) (hk : 0 < κ) (hj : κ ≤ x j)
    (hM : ∑ i, x i ≤ M) :
    Real.log (1 + κ) / 2 ≤ traceDrop x ∧ traceDrop x ≤ Real.log M := by
  classical
  have hlo : 1 + κ ≤ ∑ i, x i := by
    calc
      _ ≤ x g + x j := by rw [hg]; exact add_le_add_right hj _
      _ = ∑ i ∈ ({g, j} : Finset ι), x i := (sum_pair hgj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hx i)
  have hsq : 1 ≤ ∑ i, x i ^ 2 := by
    calc
      _ = x g ^ 2 := by rw [hg, one_pow]
      _ ≤ _ := single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg (x i)) (mem_univ g)
  have hle : ∑ i, x i ^ 2 ≤ ∑ i, x i := by
    refine sum_le_sum fun i _ => ?_
    rw [sq]
    exact mul_le_of_le_one_right (hx i) (h1 i)
  unfold traceDrop
  constructor
  · linarith [Real.log_le_log (by positivity) hlo, Real.log_le_log (by linarith) hle]
  · linarith [Real.log_nonneg hsq, Real.log_le_log (by linarith) hM]

/-- Instantiation on nonnegative eigenvalue ratios, including the power law
for doubling the length. -/
theorem spectral_bounds {r : ι → ℝ} {g j : ι} {κ M : ℝ} {n : ℕ}
    (hr : ∀ i, 0 ≤ r i) (h1 : ∀ i, r i ≤ 1)
    (hg : r g = 1) (hgj : g ≠ j) (hk : 0 < κ) (hj : κ ≤ r j ^ n)
    (hM : ∑ i, r i ^ n ≤ M) :
    let d := Real.log (∑ i, r i ^ n) - Real.log (∑ i, r i ^ (2 * n)) / 2
    Real.log (1 + κ) / 2 ≤ d ∧ d ≤ Real.log M := by
  have h := trace_bounds (x := fun i => r i ^ n)
    (fun i => pow_nonneg (hr i) n) (fun i => pow_le_one₀ (hr i) (h1 i))
    (by rw [hg, one_pow]) hgj hk hj hM
  simpa only [traceDrop, mul_comm 2 n, pow_mul] using h

private theorem dyadic_le {q : ℕ → ℝ} {a : ℝ} {n : ℕ}
    (hn : 0 < n) (hq : Tendsto q atTop (𝓝 a))
    (hstep : ∀ m ≥ n, q m ≤ q (2 * m)) : q n ≤ a := by
  have hLim : Tendsto (fun k : ℕ => 2 ^ k * n) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right _ hn)
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  apply ge_of_tendsto (hq.comp hLim)
  refine Eventually.of_forall fun k => ?_
  change q n ≤ q (2 ^ k * n)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact ih.trans (hstep _ (Nat.le_mul_of_pos_left _ (by positivity)))

/-- Telescope the upper bound by subtracting its exact dyadic antiderivative. -/
theorem bulk_upper {p : ℕ → ℝ} {a C : ℝ} {n : ℕ}
    (hn : 0 < n) (hp : Tendsto p atTop (𝓝 a))
    (hstep : ∀ m ≥ n, (m:ℝ)^3 * (p m - p (2 * m)) ≤ C) :
    (n:ℝ)^3 * (p n - a) ≤ 8 * C / 7 := by
  let q := fun m : ℕ => p m - (8 * C / 7) / (m:ℝ)^3
  have hLim : Tendsto (fun m : ℕ => (m:ℝ)^3) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_pow] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp
        (tendsto_atTop_mono (fun m : ℕ => Nat.le_self_pow (by decide : 3 ≠ 0) m) tendsto_id)
  have hq : Tendsto q atTop (𝓝 a) := by
    simpa only [sub_zero] using hp.sub (hLim.const_div_atTop (8 * C / 7))
  have hmon : ∀ m ≥ n, q m ≤ q (2 * m) := by
    intro m hm
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hn.trans_le hm
    dsimp [q]
    push_cast
    field_simp
    linarith [hstep m hm]
  have hu := dyadic_le hn hq hmon
  dsimp [q] at hu
  have hn' : 0 < (n:ℝ) := by positivity
  field_simp at hu
  linarith

/-- Both endpoints have the sharp geometric factor 8/7. -/
theorem bulk_bounds {p : ℕ → ℝ} {a c C : ℝ} {n : ℕ}
    (hn : 0 < n) (hp : Tendsto p atTop (𝓝 a))
    (hstep : ∀ m ≥ n, c ≤ (m:ℝ)^3 * (p m - p (2 * m)) ∧
      (m:ℝ)^3 * (p m - p (2 * m)) ≤ C) :
    8 * c / 7 ≤ (n:ℝ)^3 * (p n - a) ∧
      (n:ℝ)^3 * (p n - a) ≤ 8 * C / 7 := by
  refine ⟨?_, bulk_upper hn hp (fun m hm => (hstep m hm).2)⟩
  have h := bulk_upper (p := fun m => -p m) (C := -c) hn hp.neg (by
    intro m hm
    linarith [(hstep m hm).1])
  linarith


/-- The unknown Perron factor cancels between a trace and its doubling.
Here b is λ₀^n, and each xᵢ is a normalized eigenvalue raised to n. -/
theorem normalization {x : ι → ℝ} {g : ι} {b : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hg : x g = 1) (hb : 0 < b) :
    Real.log (∑ i, b * x i) - Real.log (∑ i, (b * x i)^2) / 2 = traceDrop x := by
  have hpos : 0 < ∑ i, x i := by
    have h := single_le_sum (f := x) (fun i _ => hx i) (mem_univ g)
    exact lt_of_lt_of_le (by rw [hg]; exact zero_lt_one) h
  have hspos : 0 < ∑ i, x i ^ 2 := by
    have h := single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg (x i)) (mem_univ g)
    exact lt_of_lt_of_le (by rw [hg, one_pow]; exact zero_lt_one) h
  simp only [mul_pow, ← Finset.mul_sum]
  rw [Real.log_mul hb.ne' hpos.ne', Real.log_mul (by positivity) hspos.ne', Real.log_pow]
  unfold traceDrop
  push_cast
  ring

/-- A certificate for a single axis. Each axis may have a different dimension. -/
def axis (d M : ℝ) : Prop :=
  ∃ (k : ℕ) (x : Fin k → ℝ) (g : Fin k), (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ 1) ∧
    x g = 1 ∧ (∑ i, x i) ≤ M ∧ d = traceDrop x

/-- The two later axes only require the ground state and the trace bound. -/
theorem axis_bounds {d M : ℝ} (h : axis d M) : 0 ≤ d ∧ d ≤ Real.log M := by
  obtain ⟨k, x, g, hx, h1, hg, hM, rfl⟩ := h
  have hsq : 1 ≤ ∑ i, x i ^ 2 := by
    have h := single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg (x i)) (mem_univ g)
    simpa only [hg, one_pow] using h
  have hle : ∑ i, x i ^ 2 ≤ ∑ i, x i := by
    refine sum_le_sum fun i _ => ?_
    rw [sq]
    exact mul_le_of_le_one_right (hx i) (h1 i)
  unfold traceDrop
  constructor
  · linarith [Real.log_nonneg hsq, Real.log_le_log (by linarith) hle]
  · linarith [Real.log_nonneg hsq, Real.log_le_log (by linarith) hM]

/-- Doubling the three axes successively changes the volume by factors 1, 2, 4
relative to the original cube. Only the initial square section needs a slow mode. -/
theorem cubic_bulk {p : ℕ → ℝ} {a κ M : ℝ} {n : ℕ}
    (hn : 0 < n) (hp : Tendsto p atTop (𝓝 a)) (hk : 0 < κ)
    (hstep : ∀ m ≥ n, ∃ (k : ℕ) (x : Fin k → ℝ) (g j : Fin k) (d e : ℝ),
      (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ 1) ∧ x g = 1 ∧ g ≠ j ∧ κ ≤ x j ∧
      (∑ i, x i) ≤ M ∧ axis d M ∧ axis e M ∧
      (m:ℝ)^3 * (p m - p (2 * m)) = traceDrop x + d / 2 + e / 4) :
    4 * Real.log (1 + κ) / 7 ≤ (n:ℝ)^3 * (p n - a) ∧
      (n:ℝ)^3 * (p n - a) ≤ 2 * Real.log M := by
  have h := bulk_bounds (c := Real.log (1 + κ) / 2) (C := 7 * Real.log M / 4) hn hp (by
    intro m hm
    obtain ⟨k, x, g, j, d, e, hx, h1, hg, hgj, hj, hM, hd, he, heq⟩ := hstep m hm
    obtain ⟨hl, hu⟩ := trace_bounds hx h1 hg hgj hk hj hM
    obtain ⟨dl, du⟩ := axis_bounds hd
    obtain ⟨el, eu⟩ := axis_bounds he
    rw [heq]
    constructor <;> linarith)
  constructor <;> linarith [h.1, h.2]


/-- Heat trace of the nonnegative transfer energies. -/
def heat (ε : ι → ℝ) (t : ℝ) : ℝ := ∑ i, Real.exp (-t * ε i)

/-- Count by index, retaining multiplicity and the ground state. -/
def countBelow (ε : ι → ℝ) (E : ℝ) : ℝ := ∑ i, if ε i ≤ E then (1:ℝ) else 0

/-- Finite Tauberian comparison. The second time may be rounded down, e.g.
one can take u = floor(t/2) when the trace inputs are only at integer times. -/
theorem heat_count {ε : ι → ℝ} {t u E : ℝ}
    (hε : ∀ i, 0 ≤ ε i) (ht : 0 ≤ t) (hu : u ≤ t) :
    heat ε t - Real.exp (-(t-u) * E) * heat ε u ≤ countBelow ε E ∧
      countBelow ε E ≤ Real.exp (t * E) * heat ε t := by
  unfold heat countBelow
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  constructor
  · refine sum_le_sum fun i _ => ?_
    by_cases hi : ε i ≤ E
    · rw [ite_eq_left hi]
      have h := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr ht) (hε i))
      exact (sub_le_self _ (by positivity)).trans h
    · rw [ite_eq_right hi, sub_nonpos, ← Real.exp_add, Real.exp_le_exp]
      have h := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (le_of_not_ge hi))
      linarith
  · refine sum_le_sum fun i _ => ?_
    by_cases hi : ε i ≤ E
    · rw [ite_eq_left hi, ← Real.exp_add, Real.one_le_exp_iff]
      linarith [mul_nonneg ht (sub_nonneg.mpr hi)]
    · rw [ite_eq_right hi]
      positivity

end IsingCritical

#print axioms IsingCritical.trace_bounds
#print axioms IsingCritical.spectral_bounds
#print axioms IsingCritical.bulk_upper
#print axioms IsingCritical.bulk_bounds

#print axioms IsingCritical.normalization
#print axioms IsingCritical.axis_bounds
#print axioms IsingCritical.cubic_bulk
#print axioms IsingCritical.heat_count
