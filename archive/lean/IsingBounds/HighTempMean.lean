import IsingBounds.ResponseChi

/-!
# Recovering the mean Fejér square at finite susceptibility

A(n) is the second partial sum and has increments S(n). Secants on both
sides of n bound S(n), since the Fejér squares are nonnegative.
-/
noncomputable section
open Filter Topology Finset
namespace IsingBounds
namespace HighTemp

def S (G : ℕ → ℝ) (n : ℕ) := ∑ j ∈ range n, D G (j+1)
private def A (G : ℕ → ℝ) (n : ℕ) := (D (D G) n - n)/2

private theorem A_eq (G : ℕ → ℝ) (n : ℕ) :
    4 * A G n = (n:ℝ)^2 * X G n := by
  by_cases hn : n = 0
  · simp [hn, A, D]
  rw [A, D, X]
  field_simp
  ring

private theorem A_succ (G : ℕ → ℝ) (n : ℕ) : A G (n+1) = A G n + S G n := by
  unfold A S
  rw [D_succ, Nat.cast_succ]
  ring

variable {b : ℕ → Box} {G : ℕ → ℝ} (s : Stable b G)
include s

private theorem S_mono : Monotone (S G) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold S
  rw [sum_range_succ]
  exact le_add_of_nonneg_right (s.bounds _).1

private theorem secant (n k : ℕ) :
    (k:ℝ)*S G n ≤ A G (n+k) - A G n ∧
    A G (n+k) - A G n ≤ (k:ℝ)*S G (n+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, A_succ, Nat.cast_succ]
    have h := S_mono s (Nat.le_add_right n k)
    have h' := S_mono s (Nat.le_succ (n+k))
    constructor
    · linarith only [ih.1,h]
    · linarith only [ih.2,h',mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α:=ℝ) k)]

variable {χ : ℝ}
    (hc : Tendsto (fun t => bulkMag G t / ((1-t)/(1+t))) (𝓝[<] 1) (𝓝 χ))
include hc

private theorem A_le (n : ℕ) : 4 * A G n ≤ (n:ℝ)^2 * χ := by
  rw [A_eq]
  by_cases hn : n = 0
  · simp [hn]
  exact mul_le_mul_of_nonneg_left (s.X_le_chi_limit hc (Nat.pos_of_ne_zero hn)) (sq_nonneg _)

theorem mean_estimate {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |S G n - χ/2*n| ≤ ε*n := by
  have hc0 : 0 ≤ χ := by simpa [X] using s.X_le_chi_limit hc (n:=1) (by decide)
  let δ := ε / (4*(χ+ε))
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : δ*(4*(χ+ε)) = ε := div_mul_cancel₀ _ (by positivity)
  have hda : δ ≤ 1/4 := by
    unfold δ
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hdc : δ*χ ≤ ε := by linarith [mul_pos hd he]
  filter_upwards [(s.X_tendsto_chi hc).eventually
    (lt_mem_nhds (show χ-δ*ε < χ by linarith [mul_pos hd he])),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/δ))] with n hn hn'
  have hn1 : 1/δ ≤ (n:ℝ) := hn'
  have hn2 : 1 ≤ δ*n := by linarith [(div_le_iff₀ hd).mp hn1]
  let k := ⌈δ*(n:ℝ)⌉₊
  have hk1 : δ*n ≤ (k:ℝ) := Nat.le_ceil _
  have hk2 : (k:ℝ) ≤ 2*δ*n := by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ δ*(n:ℝ))]
  have hkp : 0 < (k:ℝ) := by linarith
  have hkn : k ≤ n := by
    have h : (k:ℝ) ≤ n := by linarith [mul_le_mul_of_nonneg_right hda (Nat.cast_nonneg (α:=ℝ) n)]
    exact_mod_cast h
  have h1 : 4*A G n ≥ (n:ℝ)^2 * (χ-δ*ε) := by
    rw [A_eq]
    exact mul_le_mul_of_nonneg_left (le_of_lt hn) (sq_nonneg _)
  have h2 := A_le s hc (n+k)
  have h3 := A_le s hc (n-k)
  rw [Nat.cast_add] at h2
  rw [Nat.cast_sub hkn] at h3
  have h4 := (secant s n k).1
  have h5 := (secant s (n-k) k).2
  rw [Nat.sub_add_cancel hkn] at h5
  have h6 : χ*k ≤ 2*ε*n := by
    linarith only [mul_le_mul_of_nonneg_left hk2 hc0,
      mul_le_mul_of_nonneg_right hdc (Nat.cast_nonneg (α:=ℝ) n)]
  have h7 := mul_le_mul_of_nonneg_right h6 hkp.le
  have h8 := mul_le_mul_of_nonneg_right hk1 (show 0 ≤ ε*(n:ℝ) by positivity)
  have h9 : 0 ≤ ε*n*(k:ℝ) := by positivity
  apply abs_le.mpr
  constructor <;> apply le_of_mul_le_mul_left _ hkp
  · linarith only [h1,h3,h5,h7,h8,h9]
  · linarith only [h1,h2,h4,h7,h8,h9]

theorem mean_limit : Tendsto (fun n => S G n / n) atTop (𝓝 (χ/2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [mean_estimate s hc (show 0 < ε/2 by positivity), eventually_gt_atTop 0]
    with n h hn
  have hpos : 0 < (n:ℝ) := by positivity
  rw [Real.dist_eq, div_sub' hpos.ne', mul_comm (n:ℝ) (χ/2), abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
  linarith [mul_pos he hpos]

end HighTemp
end IsingBounds
