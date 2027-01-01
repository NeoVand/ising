import RefineScalar

/-! A single closed quadratic expression bounds the Perron power at
least as well as any number of lower-endpoint updates. -/
noncomputable section
open Real Finset IsingBand FieldBand
namespace MomentInterval

def step (u v l : ℝ) := hi (v/(1+(u/l^2-1)^2))
def tight (u v : ℝ) := √(sharp u v)
def iterate (u v : ℝ) : ℕ → ℝ
  | 0 => lo u v
  | i+1 => step u v (iterate u v i)

variable {u v x y l : ℝ}

theorem step_bound (hl : 0 < l) (hly : l ≤ √y) (hu : y ≤ u)
    (hv : v ≤ y^2 + (u-y)^2) : step u v l ≤ √y := by
  have hy := sqrt_pos.mp (hl.trans_le hly)
  have hsq : l^2 ≤ y := (pow_le_pow_left₀ hl.le hly 2).trans_eq (sq_sqrt hy.le)
  have h : u-y ≤ y*(u/l^2-1) := by
    rw [mul_sub,mul_one,sub_le_sub_iff_right,mul_div_assoc',le_div_iff₀ (pow_pos hl _),
      mul_comm y u]
    exact mul_le_mul_of_nonneg_left hsq (hy.le.trans hu)
  have h' := pow_le_pow_left₀ (sub_nonneg.mpr hu) h 2
  rw [mul_pow] at h'
  unfold step hi
  apply sqrt_le_sqrt
  apply sqrt_le_iff.mpr
  exact ⟨hy.le,(div_le_iff₀ (by positivity)).mpr (by linarith only [hv,h'])⟩

theorem tight_bounds (hx : 0 < x) (hu : x^2 ≤ u) (hmin : x^4 ≤ v)
    (hmax : v ≤ x^2*u) (hr : v ≤ (x^2)^2+(u-x^2)^2) :
    0 < lo u v ∧ lo u v ≤ tight u v ∧ tight u v ≤ x ∧ x ≤ hi v := by
  have hu' : 0 < u := (pow_pos hx _).trans_le hu
  obtain ⟨hl,_,hh⟩ := perron hx hu' hmin hmax
  have hv : v ≤ u^2 := hmax.trans (by rw [sq u];exact mul_le_mul_of_nonneg_right hu hu'.le)
  exact ⟨hl,sqrt_le_sqrt (ratio_le_sharp hu'.le hv),
    sqrt_le_iff.mpr ⟨hx.le,sharp_le (sq_nonneg x) hu hmax hr⟩,hh⟩

theorem iterate_le (hu : 0 < u) (hv : 0 < v) (hvu : v ≤ u^2)
    (i : ℕ) : 0 < iterate u v i ∧ iterate u v i ≤ tight u v := by
  have hy : sharp u v ≤ u := sharp_le hu.le le_rfl ((sq u).symm ▸ hvu)
    (by simpa using hvu)
  induction i with
  | zero =>
    exact ⟨sqrt_pos_of_pos (div_pos hv hu),sqrt_le_sqrt (ratio_le_sharp hu.le hvu)⟩
  | succ i ih =>
    rw [iterate]
    exact ⟨sqrt_pos_of_pos (sqrt_pos_of_pos (div_pos hv (by positivity))),
      step_bound ih.1 ih.2 hy (sharp_remainder u v)⟩

variable {n : ℕ} [NeZero n] (S : Spectrum n) {lam : ℝ} (hlam : 0 < lam)
    (hv : ∀ i ∈ S.modes, S.val i ≤ 1)

include hlam in
theorem ground_remainder :
    Z S lam 0 (4*n) ≤ ((lam^n)^2)^2 + (Z S lam 0 (2*n) - (lam^n)^2)^2 := by
  rw [zero_scale S lam 4,zero_scale S lam 2]
  have hs := moment_square S 0 (2*n)
  rw [show 2*(2*n)=4*n by omega] at hs
  linarith only [mul_le_mul_of_nonneg_left hs (pow_pos (pow_pos hlam n) 4).le]

include hlam hv in
theorem tightened :
    let u := Z S lam 0 (2*n)
    let v := Z S lam 0 (4*n)
    0 < lo u v ∧ lo u v ≤ tight u v ∧ tight u v ≤ lam^n ∧ lam^n ≤ hi v ∧
    ∀ i, 0 < iterate u v i ∧ iterate u v i ≤ tight u v := by
  obtain ⟨hu,hmin,hmax⟩ := ground S hlam hv
  have hu' : (lam^n)^2 ≤ Z S lam 0 (2*n) := by
    rw [zero_scale S lam 2]
    exact le_mul_of_one_le_right (sq_nonneg _) (by linarith [mom_nonneg S 0 (2*n)])
  obtain ⟨hl,hl',ht,hh⟩ := tight_bounds (pow_pos hlam n) hu' hmin hmax (ground_remainder S hlam)
  refine ⟨hl,hl',ht,hh,iterate_le hu ((pow_pos (pow_pos hlam _) _).trans_le hmin) ?_⟩
  exact hmax.trans (by rw [sq (Z _ _ _ _)];exact mul_le_mul_of_nonneg_right hu' hu.le)

end MomentInterval
#print axioms MomentInterval.step_bound
#print axioms MomentInterval.tight_bounds
#print axioms MomentInterval.iterate_le
#print axioms MomentInterval.ground_remainder
#print axioms MomentInterval.tightened

