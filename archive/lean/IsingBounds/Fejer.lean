import IsingBounds.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Fejér averages of a finite Lee–Yang spectrum

The trigonometric polynomial is handled by its second differences. This avoids
division at an angle equal to zero modulo two pi.
-/
noncomputable section
open Finset

namespace IsingBounds

private def cWave (θ : ℝ) (k : ℕ) := Real.cos ((k : ℝ) * θ)

/-- The unnormalized Fejér kernel, including the order-zero convention. -/
def fejerD (θ : ℝ) (n : ℕ) : ℝ := D (fun k => Real.cos ((k : ℝ) * θ)) n

private theorem D_alt (G : ℕ → ℝ) (n : ℕ) :
    D G n = n + 2 * ∑ j ∈ range n, ((n:ℝ) - (j+1)) * G (j+1) := by
  cases n with
  | zero => simp [D]
  | succ k => simp [D, sum_range_succ]

theorem D_succ (G : ℕ → ℝ) (n : ℕ) :
    D G (n+1) = D G n + 1 + 2 * ∑ j ∈ range n, G (j+1) := by
  rw [D_alt G n]
  unfold D
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have shift : ∀ j : ℕ, ((n:ℝ) + 1 - (j+1)) * G (j+1) =
      ((n:ℝ) - (j+1)) * G (j+1) + G (j+1) := by
    intro j
    ring
  simp_rw [shift]
  rw [sum_add_distrib]
  ring

theorem D_recurrence (G : ℕ → ℝ) (n : ℕ) :
    D G (n+2) = 2 * D G (n+1) - D G n + 2 * G (n+1) := by
  rw [D_succ G (n+1), D_succ G n, sum_range_succ]
  ring

private theorem cWave_rec (θ : ℝ) (n : ℕ) :
    cWave θ (n+2) = 2 * Real.cos θ * cWave θ (n+1) - cWave θ n := by
  have h := Real.cos_add ((n+1:ℝ)*θ) θ
  have g := Real.cos_sub ((n+1:ℝ)*θ) θ
  rw [show (n+1:ℝ)*θ+θ=(n+2:ℝ)*θ by ring] at h
  rw [show (n+1:ℝ)*θ-θ=(n:ℝ)*θ by ring] at g
  simp only [cWave, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  linear_combination h + g

theorem fejerD_identity (θ : ℝ) (n : ℕ) :
    (1 - Real.cos θ) * fejerD θ n = 1 - Real.cos ((n : ℝ) * θ) := by
  change (1 - Real.cos θ) * D (cWave θ) n = 1 - cWave θ n
  induction n using Nat.twoStepInduction with
  | zero => simp [D, cWave]
  | one => simp [D, cWave]
  | more n ih ih' =>
    rw [D_recurrence, cWave_rec]
    linear_combination 2 * ih' - ih

theorem fejerD_rec (θ : ℝ) (n : ℕ) :
    fejerD θ (n+2) = 2 * Real.cos θ * fejerD θ (n+1) - fejerD θ n + 2 := by
  unfold fejerD
  rw [D_recurrence]
  have h := fejerD_identity θ (n+1)
  unfold fejerD at h
  linear_combination 2 * h

theorem fejerD_le_sq (θ : ℝ) (n : ℕ) : fejerD θ n ≤ (n:ℝ)^2 := by
  induction n with
  | zero => simp [fejerD,D]
  | succ n ih =>
    have h : (∑ j ∈ range n, cWave θ (j+1)) ≤ (n:ℝ) := by
      calc
        _ ≤ ∑ _j ∈ range n, (1:ℝ) := sum_le_sum (fun _ _ => Real.cos_le_one _)
        _ = _ := by simp
    change D (cWave θ) (n+1) ≤ _
    change D (cWave θ) n ≤ _ at ih
    rw [D_succ, Nat.cast_succ]
    linear_combination ih + 2 * h

/-- The Fejér square written in real coordinates, so no branch or singular
angle needs to be excluded. -/
theorem fejerD_square (θ : ℝ) (n : ℕ) :
    fejerD θ n = (∑ j ∈ range n, Real.cos ((j:ℝ)*θ))^2 +
      (∑ j ∈ range n, Real.sin ((j:ℝ)*θ))^2 := by
  unfold fejerD
  induction n with
  | zero => simp [D]
  | succ n ih =>
    rw [D_succ, ih, sum_range_succ, sum_range_succ]
    have inner :
        (∑ j ∈ range n, Real.cos (((j+1:ℕ):ℝ)*θ)) =
        Real.cos ((n:ℝ)*θ) * (∑ j ∈ range n, Real.cos ((j:ℝ)*θ)) +
        Real.sin ((n:ℝ)*θ) * (∑ j ∈ range n, Real.sin ((j:ℝ)*θ)) := by
      rw [← sum_range_reflect, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      rw [← Real.cos_sub]
      have hjn := mem_range.mp hj
      rw [show n - 1 - j + 1 = n - j by omega, Nat.cast_sub hjn.le, sub_mul]
    rw [inner]
    linear_combination -(Real.cos_sq_add_sin_sq ((n:ℝ)*θ))

theorem fejerD_nonneg (θ : ℝ) (n : ℕ) : 0 ≤ fejerD θ n := by
  rw [fejerD_square]
  positivity

private theorem den_pos {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) (θ : ℝ) :
    0 < 1 - 2*t*Real.cos θ + t^2 := by
  have a := sq_pos_of_pos (sub_pos.mpr ht1)
  have b := mul_nonneg ht (sub_nonneg.mpr (Real.cos_le_one θ))
  linarith

/-- A single Poisson kernel controls the unnormalized Fejér kernel. -/
theorem fejerD_le_poisson (θ : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    fejerD θ n ≤ 2 * (n:ℝ) * poisson ((n-1)/(n+1)) θ := by
  let t : ℝ := ((n:ℝ)-1)/(n+1)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have ht1 : t < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h2 : (1 - Real.cos θ) * fejerD θ n ≤ 2 := by
    rw [fejerD_identity]
    linarith [Real.neg_one_le_cos ((n:ℝ)*θ)]
  unfold poisson
  rw [← mul_div_assoc, le_div_iff₀ (den_pos ht ht1 θ)]
  calc
    _ = (1-t)^2 * fejerD θ n + 2*t*((1-Real.cos θ) * fejerD θ n) := by
      dsimp [t]; ring
    _ ≤ (1-t)^2 * (n:ℝ)^2 + 2*t*2 := add_le_add
      (mul_le_mul_of_nonneg_left (fejerD_le_sq θ n) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ ≤ _ := by
      dsimp [t]
      field_simp
      nlinarith

variable {ι : Type} [Fintype ι]

theorem D_moment (w θ : ι → ℝ) (hs : ∑ i, w i = 1) (n : ℕ) :
    D (moment w θ) n = ∑ i, w i * fejerD (θ i) n := by
  unfold fejerD D moment
  simp only [mul_add, sum_add_distrib]
  rw [← sum_mul, hs, one_mul]
  simp_rw [mul_sum]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem D_squares {ι : Type} [Fintype ι] (w θ : ι → ℝ) (hs : ∑ i, w i = 1) (n : ℕ) :
    D (moment w θ) n =
      ∑ i, w i * ((∑ j ∈ range n, Real.cos ((j:ℝ)*θ i))^2 +
        (∑ j ∈ range n, Real.sin ((j:ℝ)*θ i))^2) := by
  simp_rw [D_moment w θ hs, fejerD_square]

theorem D_bound (w θ : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hm : ∀ t : ℝ, 0 ≤ t → t < 1 → mag w θ t ≤ 1) (n : ℕ) :
    0 ≤ D (moment w θ) n ∧ D (moment w θ) n ≤ 2 * n := by
  rw [D_moment w θ hs]
  refine ⟨sum_nonneg (fun i _ => mul_nonneg (hw i) (fejerD_nonneg _ _)), ?_⟩
  by_cases hn : n = 0
  · simp [hn, fejerD, D]
  have hn' : 1 ≤ n := Nat.pos_of_ne_zero hn
  have hn'' : (1 : ℝ) ≤ n := by exact_mod_cast hn'
  let t : ℝ := ((n:ℝ)-1)/(n+1)
  have ht : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have ht1 : t < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  calc
    _ ≤ ∑ i, w i * (2 * n * poisson t (θ i)) :=
      sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (fejerD_le_poisson (θ i) n hn') (hw i))
    _ = 2*n * mag w θ t := by
      rw [mag, mul_sum]
      exact sum_congr rfl (fun i _ => by ring)
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (hm t ht ht1)

private theorem kernel_summable (θ : ℝ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    Summable (fun j : ℕ => fejerD θ (j+k) * t^j) := by
  have g := summable_geometric_of_lt_one ht ht1
  have h := summable_pow_mul_geometric_of_norm_lt_one 2
    (show ‖t‖ < 1 by simpa only [Real.norm_eq_abs, abs_of_nonneg ht])
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (fejerD_nonneg θ _) (pow_nonneg ht _))
    (fun j => ?_) ((h.add (g.mul_left ((k:ℝ)^2))).mul_left 2)
  calc
    _ ≤ ((j+k:ℕ):ℝ)^2 * t^j :=
      mul_le_mul_of_nonneg_right (fejerD_le_sq _ _) (pow_nonneg ht _)
    _ ≤ 2 * ((j:ℝ)^2 + (k:ℝ)^2) * t^j := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht _)
      push_cast
      nlinarith [sq_nonneg ((j:ℝ) - k)]
    _ = _ := by rw [mul_assoc, add_mul]

private theorem kernel_step (θ : ℝ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    (∑' j : ℕ, fejerD θ (j+k) * t^j) =
      fejerD θ k + t * ∑' j : ℕ, fejerD θ (j+(k+1)) * t^j := by
  rw [(kernel_summable θ k ht ht1).tsum_eq_zero_add, zero_add, pow_zero,
    mul_one, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro j
  rw [show j+1+k = j+(k+1) by omega, pow_succ]
  ring

/-- The generating series of the individual Fejér squares. -/
theorem fejerD_hasSum (θ : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun j : ℕ => fejerD θ (j+1) * t^j) (poisson t θ / (1-t)^2) := by
  let F (k : ℕ) := ∑' j : ℕ, fejerD θ (j+k) * t^j
  have h0 : F 0 = t * F 1 := by
    simpa [F, show fejerD θ 0 = 0 by simp [fejerD, D]] using kernel_step θ 0 ht ht1
  have h1 : F 1 = 1 + t * F 2 := by
    simpa [F, show fejerD θ 1 = 1 by simp [fejerD, D]] using kernel_step θ 1 ht ht1
  have h2 : F 2 = 2 * Real.cos θ * F 1 - F 0 + 2 * (1-t)⁻¹ := by
    have g := ((hasSum_geometric_of_lt_one ht ht1).mul_left 2)
    have h := ((((kernel_summable θ 1 ht ht1).hasSum.mul_left (2*Real.cos θ)).sub
      (kernel_summable θ 0 ht ht1).hasSum).add g).tsum_eq
    refine Eq.trans ?_ h
    apply tsum_congr
    intro j
    rw [fejerD_rec, Nat.add_zero]
    simp only [add_mul, sub_mul, mul_assoc, Nat.add_zero]
  have h3 : (1-2*t*Real.cos θ+t^2)*F 1 = 1 + 2*t*(1-t)⁻¹ := by
    rw [h0] at h2
    linear_combination h1 + t * h2
  have ident : F 1 = poisson t θ / (1-t)^2 := by
    rw [← mul_right_inj' (den_pos ht ht1 θ).ne', h3, poisson]
    have a := (den_pos ht ht1 θ).ne'
    have b := (sub_pos.mpr ht1).ne'
    field_simp
    ring
  rw [← ident]
  exact (kernel_summable θ 1 ht ht1).hasSum

/-- On any normalized finite spectrum, the generating series recovers the
magnetization at all nonnegative fugacities strictly below one. -/
theorem D_hasSum (w θ : ι → ℝ) (hs : ∑ i, w i = 1)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun n : ℕ => D (moment w θ) (n+1) * t^n) (mag w θ t / (1-t)^2) := by
  have h : HasSum (fun j : ℕ => ∑ i, w i * (fejerD (θ i) (j+1) * t^j))
      (∑ i, w i * (poisson t (θ i) / (1-t)^2)) :=
    hasSum_sum (f := fun i (j : ℕ) => w i * (fejerD (θ i) (j+1) * t^j))
      (fun i _ => (fejerD_hasSum (θ i) ht ht1).mul_left (w i))
  simpa only [D_moment w θ hs, mag, div_eq_mul_inv, sum_mul, mul_assoc] using h

theorem D_mag (w θ : ι → ℝ) (hs : ∑ i, w i = 1)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    (1-t)^2 * (∑' n : ℕ, D (moment w θ) (n+1) * t^n) = mag w θ t := by
  rw [(D_hasSum w θ hs ht ht1).tsum_eq,
    mul_div_cancel₀ _ (pow_ne_zero 2 (sub_pos.mpr ht1).ne')]

end IsingBounds
