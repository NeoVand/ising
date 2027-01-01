import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cubic excess and its entropy correction

The argument uses only convergence of the pressure, convergence of the
volume-scaled doubling decrement, and convergence of the transfer entropy
to the same amplitude. The second part derives the entropy step from the
centered shape function with a horizontal tangent. No physical input is
postulated as an axiom.

The dyadic comparison through `bulk_bounds` is reproduced from
`critical/Trace.lean` in a separate namespace to keep this check standalone.
-/

open Filter Topology
noncomputable section
namespace IsingWinding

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


/-- A tail bound for the doubling decrements gives a sharp tail bound for
the excess. The error factor 8/7 is the sum of the dyadic volume weights. -/
theorem excess_error {p d : ℕ → ℝ} {a D δ : ℝ} {n : ℕ}
    (hn : 0 < n) (hp : Tendsto p atTop (𝓝 a))
    (hstep : ∀ m ≥ n, (m:ℝ)^3 * (p m - p (2 * m)) = d m)
    (hδ : ∀ m ≥ n, |d m - D| ≤ δ) :
    |(n:ℝ)^3 * (p n - a) - 8 * D / 7| ≤ 8 * δ / 7 := by
  have h := bulk_bounds (c := D - δ) (C := D + δ) hn hp (by
    intro m hm
    rw [hstep m hm]
    obtain ⟨hl, hu⟩ := abs_le.mp (hδ m hm)
    constructor <;> linarith)
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-- The limiting excess follows from convergence of the volume-scaled
pressure decrement. The relation need only hold for all sufficiently
large sizes, avoiding any small periodic box convention. -/
theorem excess_limit {p d : ℕ → ℝ} {a D : ℝ}
    (hp : Tendsto p atTop (𝓝 a)) (hd : Tendsto d atTop (𝓝 D))
    (hstep : ∀ᶠ n : ℕ in atTop, (n:ℝ)^3 * (p n - p (2 * n)) = d n) :
    Tendsto (fun n : ℕ => (n:ℝ)^3 * (p n - a)) atTop (𝓝 (8 * D / 7)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hstep.and (Metric.tendsto_nhds.mp hd (ε/2) (by positivity)))
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hn'
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (excess_error (d := d) (δ := ε/2) hn' hp
    (fun m hm => (hN m (hn.trans hm)).1) (by
      intro m hm
      have h := (hN m (hn.trans hm)).2
      rw [Real.dist_eq] at h
      exact h.le)) (by linarith)

/-- In the reverse direction, convergence of the excess forces convergence
of the doubling decrement, without a separate hypothesis on the pressure. -/
theorem decrement_limit {p : ℕ → ℝ} {a A : ℝ}
    (h : Tendsto (fun n : ℕ => (n:ℝ)^3 * (p n - a)) atTop (𝓝 A)) :
    Tendsto (fun n : ℕ => (n:ℝ)^3 * (p n - p (2 * n))) atTop (𝓝 (7 * A / 8)) := by
  have hdouble : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by decide : 0 < 2)) tendsto_id
  have hd := h.sub ((h.comp hdouble).div_const 8)
  rw [show A - A / 8 = 7 * A / 8 by ring] at hd
  apply hd.congr'
  refine Eventually.of_forall fun n => ?_
  simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Subtracting an entropy with the same limiting amplitude removes the
entire leading pressure error. -/
theorem entropy_correction {p H : ℕ → ℝ} {a A : ℝ}
    (hp : Tendsto (fun n : ℕ => (n:ℝ)^3 * (p n - a)) atTop (𝓝 A))
    (hH : Tendsto H atTop (𝓝 A)) :
    Tendsto (fun n : ℕ => (n:ℝ)^3 * (p n - H n / (n:ℝ)^3 - a)) atTop (𝓝 0) := by
  have h := hp.sub hH
  rw [sub_self] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by positivity
  field_simp
  ring

/-- The two conditional steps composed. -/
theorem corrected_limit {p d H : ℕ → ℝ} {a D : ℝ}
    (hp : Tendsto p atTop (𝓝 a)) (hd : Tendsto d atTop (𝓝 D))
    (hstep : ∀ᶠ n : ℕ in atTop, (n:ℝ)^3 * (p n - p (2 * n)) = d n)
    (hH : Tendsto H atTop (𝓝 (8 * D / 7))) :
    Tendsto (fun n : ℕ => (n:ℝ)^3 * (p n - H n / (n:ℝ)^3 - a)) atTop (𝓝 0) :=
  entropy_correction (excess_limit hp hd hstep) hH


/-! ## A direct entropy squeeze

Take xᵢ = n log λᵢ − n³p. Then shape x s is the logarithmic partition
function at aspect ratio s after subtracting the bulk term. A first-order
bound on its limiting shape at the cube suffices, without interchanging
differentiation and the infinite-volume limit.
-/

section Finite
variable {ι : Type*} [Fintype ι] [Nonempty ι]

def shape (x : ι → ℝ) (s : ℝ) := Real.log (∑ i, Real.exp (s * x i))

def weight (x : ι → ℝ) (i : ι) := Real.exp (x i - shape x 1)

def entropy (x : ι → ℝ) := - ∑ i, weight x i * Real.log (weight x i)

theorem sum_weights (x : ι → ℝ) : ∑ i, weight x i = 1 := by
  have hZ : 0 < ∑ i, Real.exp (x i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  simp only [weight, shape, one_mul, Real.exp_sub, Real.exp_log hZ,
    div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hZ.ne']

/-- The mean of the centered log eigenvalues is exactly the residual
after subtracting the entropy. -/
theorem entropy_identity (x : ι → ℝ) :
    shape x 1 - entropy x = ∑ i, weight x i * x i := by
  have hlog : ∀ i, Real.log (weight x i) = x i - shape x 1 :=
    fun i => Real.log_exp _
  simp only [entropy, hlog, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_weights, one_mul]
  ring

/-- Supporting line for the finite log trace using only exp(u) ≥ 1 + u. -/
theorem entropy_support (x : ι → ℝ) (s : ℝ) :
    (s - 1) * (shape x 1 - entropy x) ≤ shape x s - shape x 1 := by
  have hs : shape (fun i => s * x i) 1 = shape x s := by
    simp only [shape, one_mul]
  have hpoint (i : ι) :
      (s - 1) * (weight x i * x i) - (shape x s - shape x 1) * weight x i +
        weight x i ≤ weight (fun j => s * x j) i := by
    let u := s * x i - shape x s - (x i - shape x 1)
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp u)
      (show 0 ≤ weight x i from (Real.exp_pos _).le)
    have hid : weight x i * Real.exp u = weight (fun j => s * x j) i := by
      unfold weight u
      rw [hs, ← Real.exp_add]
      congr 1
      ring
    rw [hid] at he
    unfold u at he
    linarith
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_weights, sum_weights, mul_one, ← entropy_identity] at h
  linarith

end Finite

/-- Convergence of the centered shape and its horizontal tangent at the cube
force entropy convergence, even when the number of states depends on n.
The tangent assumption is stated directly as two one-sided upper bounds. -/
theorem entropy_limit {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Nonempty (ι n)]
    (x : ∀ n, ι n → ℝ) {R : ℝ → ℝ}
    (hshape : ∀ s : ℝ, 0 < s → Tendsto (fun n => shape (x n) s) atTop (𝓝 (R s)))
    (hflat : ∀ ε : ℝ, 0 < ε → ∃ u : ℝ, 0 < u ∧ u < 1 ∧
      R (1-u) - R 1 < ε * u ∧ R (1+u) - R 1 < ε * u) :
    Tendsto (fun n => entropy (x n)) atTop (𝓝 (R 1)) := by
  have h1 := hshape 1 zero_lt_one
  have hr : Tendsto (fun n => shape (x n) 1 - entropy (x n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨u, hu, hu1, hl, hh⟩ := hflat ε he
    have hleft := ((hshape (1-u) (by linarith)).sub h1).eventually (gt_mem_nhds hl)
    have hright := ((hshape (1+u) (by linarith)).sub h1).eventually (gt_mem_nhds hh)
    filter_upwards [hleft, hright] with n hln hrn
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor
    · apply lt_of_mul_lt_mul_right _ hu.le
      linarith [entropy_support (x n) (1-u)]
    · apply lt_of_mul_lt_mul_right _ hu.le
      linarith [entropy_support (x n) (1+u)]
  simpa only [sub_zero, sub_sub_cancel] using h1.sub hr


/-- The one-box pressure correction is the transfer-state average
of log λ divided by the section area. -/
theorem corrected_identity {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} (hn : 0 < n) (ell : ι → ℝ) (a p : ℝ)
    (x : ι → ℝ) (hx : ∀ i, x i = (n:ℝ) * ell i - (n:ℝ)^3 * a)
    (hp : shape x 1 = (n:ℝ)^3 * (p - a)) :
    p - entropy x / (n:ℝ)^3 = (∑ i, weight x i * ell i) / (n:ℝ)^2 := by
  have he := entropy_identity x
  rw [hp] at he
  conv_rhs at he =>
    arg 2
    ext i
    rw [hx i, mul_sub, mul_left_comm (weight x i) (n:ℝ)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_weights, one_mul] at he
  have hn' : 0 < (n:ℝ) := by positivity
  field_simp
  linarith

/-- The pressure correction needs only pointwise convergence of the centered
shape at positive aspect ratios and a horizontal tangent of its limit. -/
theorem correction_of_shape {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Nonempty (ι n)]
    (x : ∀ n, ι n → ℝ) {p : ℕ → ℝ} {a : ℝ} {R : ℝ → ℝ}
    (hp : ∀ᶠ n : ℕ in atTop, shape (x n) 1 = (n:ℝ)^3 * (p n - a))
    (hshape : ∀ s : ℝ, 0 < s → Tendsto (fun n => shape (x n) s) atTop (𝓝 (R s)))
    (hflat : ∀ ε : ℝ, 0 < ε → ∃ u : ℝ, 0 < u ∧ u < 1 ∧
      R (1-u) - R 1 < ε * u ∧ R (1+u) - R 1 < ε * u) :
    Tendsto (fun n : ℕ => (n:ℝ)^3 * (p n - entropy (x n) / (n:ℝ)^3 - a))
      atTop (𝓝 0) :=
  entropy_correction ((hshape 1 zero_lt_one).congr' hp) (entropy_limit x hshape hflat)


/-- Centering by the volume term leaves the transfer-state weights unchanged. -/
theorem transfer_coordinates {ι : Type*} [Fintype ι] [Nonempty ι]
    (lam : ι → ℝ) (hpos : ∀ i, 0 < lam i) (n : ℕ) (a : ℝ) :
    let x := fun i => (n:ℝ) * Real.log (lam i) - (n:ℝ)^3 * a
    let Z := ∑ i, lam i ^ n
    shape x 1 = Real.log Z - (n:ℝ)^3 * a ∧ ∀ i, weight x i = lam i ^ n / Z := by
  intro x Z
  have hZ : 0 < Z :=
    Finset.sum_pos (fun i _ => pow_pos (hpos i) n) Finset.univ_nonempty
  have he (i : ι) : Real.exp ((n:ℝ) * Real.log (lam i)) = lam i ^ n := by
    rw [Real.exp_nat_mul, Real.exp_log (hpos i)]
  have hs : shape x 1 = Real.log Z - (n:ℝ)^3 * a := by
    simp only [shape, x, one_mul, Real.exp_sub, he, div_eq_mul_inv, ← Finset.sum_mul]
    rw [← div_eq_mul_inv, Real.log_div hZ.ne' (Real.exp_pos _).ne', Real.log_exp]
  refine ⟨hs, fun i => ?_⟩
  rw [weight, hs]
  dsimp [x]
  rw [sub_sub_sub_cancel_right, Real.exp_sub, he, Real.exp_log hZ]

/-- The exact one-box identity in transfer eigenvalue coordinates. -/
theorem single_box {ι : Type*} [Fintype ι] [Nonempty ι]
    (lam : ι → ℝ) (hpos : ∀ i, 0 < lam i) {n : ℕ} (hn : 0 < n) :
    let Z := ∑ i, lam i ^ n
    let w := fun i => lam i ^ n / Z
    let H := - ∑ i, w i * Real.log (w i)
    Real.log Z / (n:ℝ)^3 - H / (n:ℝ)^3 =
      (∑ i, w i * Real.log (lam i)) / (n:ℝ)^2 := by
  intro Z w H
  let x := fun i => (n:ℝ) * Real.log (lam i) - (n:ℝ)^3 * 0
  obtain ⟨hs, hw⟩ := transfer_coordinates lam hpos n 0
  have hn' : 0 < (n:ℝ) := by positivity
  have h := corrected_identity hn (fun i => Real.log (lam i)) 0
    (Real.log Z / (n:ℝ)^3) x (fun i => rfl) (by
      rw [show shape x 1 = Real.log Z - (n:ℝ)^3 * 0 from hs]
      field_simp)
  have hweight : weight x = w := funext hw
  unfold entropy at h
  rw [hweight] at h
  exact h

end IsingWinding

#print axioms IsingWinding.bulk_upper
#print axioms IsingWinding.bulk_bounds
#print axioms IsingWinding.excess_error
#print axioms IsingWinding.excess_limit
#print axioms IsingWinding.decrement_limit
#print axioms IsingWinding.entropy_correction
#print axioms IsingWinding.corrected_limit

#print axioms IsingWinding.sum_weights
#print axioms IsingWinding.entropy_identity
#print axioms IsingWinding.entropy_support
#print axioms IsingWinding.entropy_limit

#print axioms IsingWinding.corrected_identity
#print axioms IsingWinding.correction_of_shape

#print axioms IsingWinding.transfer_coordinates
#print axioms IsingWinding.single_box
