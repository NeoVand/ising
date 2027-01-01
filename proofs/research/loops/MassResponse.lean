import MassEstimator
open Finset IsingBand Real
noncomputable section
namespace Spin

/-! # A uniformly visible finite pole from the spin-wave response

Work on the packed coefficients of the actual conditional expectation,
without passing to the stationary inner product. -/

section Split
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    {A P : E →ₗ[ℂ] E} {ℓ η : ℝ}
    {ι : Type*}

theorem low_powers (H : Perturbs A P ℓ η) (hl : 6*η < ℓ)
    (s : Finset ι) (v : ι → E) (a : ι → ℝ)
    (hv : ∀ i ∈ s, A (v i) = a i • v i)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 4*η) (k : ℕ) :
    ‖(A^k) (∑ i ∈ s, v i)‖ ≤ (4*η)^k * ‖∑ i ∈ s, v i‖ := by
  have hn := H.nonneg
  induction k with
  | zero => simp
  | succ k ih =>
    let z := (A^k) (∑ i ∈ s, v i)
    have hm (i) (hi : i ∈ s) : A ((A^k) (v i)) = a i • (A^k) (v i) := by
      rw [← Module.End.mul_apply, ← pow_succ', pow_succ, Module.End.mul_apply,hv i hi,
        LinearMap.map_smul_of_tower]
    have hk : ℓ * ‖P z‖ ≤ 3*η*‖z‖ := by
      unfold z
      rw [map_sum]
      exact low_sum H hl s _ a hm ha
    have hs : ‖A z‖ ≤ 4*η*‖z‖ := by
      have h := (norm_sub_norm_le (A z) (ℓ • P z)).trans (H.approx z)
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < ℓ)] at h
      linarith
    rw [pow_succ' A, Module.End.mul_apply, pow_succ' (4*η),mul_assoc]
    exact hs.trans (mul_le_mul_of_nonneg_left ih (by positivity))

theorem split_residue (H : Perturbs A P ℓ η) (hl : 18*η < ℓ)
    (s : Finset ι) (v : ι → E) (a : ι → ℝ)
    (hv : ∀ i ∈ s, A (v i) = a i • v i)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 4*η)
    {x y : E} {r : ℝ} (hi : A y = r • y) (hr : ℓ-2*η ≤ r)
    (hf : P x = x) (hx : x ≠ 0) (he : x = y + ∑ i ∈ s, v i) :
    ∃ c : ℝ, 1/3 ≤ c ∧ c ≤ 5/3 ∧ ∀ k : ℕ,
      |‖(A^k) x‖ / ‖x‖ - c * r^k| ≤ (4*η)^k := by
  have hn := H.nonneg
  have hl' : 6*η < ℓ := by linarith
  have hr0 : 0 < r := by linarith
  have hx0 := norm_pos_iff.mpr hx
  let z := ∑ i ∈ s, v i
  have hs : ℓ * ‖y-P y‖ ≤ 6*η*‖y‖ := by
    simpa using high_sum H hl' ({()} : Finset Unit) (fun _ => y) (fun _ => r)
      (fun _ _ => hi) (fun _ _ => hr)
  have ht : ℓ * ‖P z‖ ≤ 3*η*‖z‖ := low_sum H hl' s v a hv ha
  have hh : z = P z - (y-P y) := by
    have hf' := hf
    rw [he,map_add] at hf'
    change P y + P z = y + z at hf'
    linear_combination (norm := abel) -hf'
  have hz : ‖z‖ ≤ 2/3*‖x‖ := by
    have hu : ‖z‖ ≤ ‖P z‖ + ‖y-P y‖ := (congrArg norm hh).le.trans (norm_sub_le _ _)
    have h1 : 3*‖y-P y‖ ≤ ‖y‖ := by
      apply le_of_mul_le_mul_left _ (by linarith : 0 < ℓ)
      linarith [mul_le_mul_of_nonneg_right hl.le (norm_nonneg y)]
    have h2 : 6*‖P z‖ ≤ ‖z‖ := by
      apply le_of_mul_le_mul_left _ (by linarith : 0 < ℓ)
      linarith [mul_le_mul_of_nonneg_right hl.le (norm_nonneg z)]
    have h3 : ‖y‖ ≤ ‖x‖ + ‖z‖ := by
      rw [show x = y+z from he]
      linarith [norm_sub_le (y+z) z,show ‖y+z-z‖ = ‖y‖ by simp]
    linarith
  have hxy : |‖x‖-‖y‖| ≤ ‖z‖ := by
    rw [show x = y+z from he]
    simpa using abs_norm_sub_norm_le (y+z) y
  refine ⟨‖y‖/‖x‖, (le_div_iff₀ hx0).mpr (by linarith [(abs_le.mp hxy).2]),
    (div_le_iff₀ hx0).mpr (by linarith [(abs_le.mp hxy).1]),?_⟩
  intro k
  have hy (t : ℕ) : (A^t) y = r^t • y := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ',Module.End.mul_apply,ih,LinearMap.map_smul_of_tower,hi,smul_smul,pow_succ]
  rw [div_mul_eq_mul_div, ← sub_div,abs_div,abs_of_pos hx0,div_le_iff₀ hx0,
    mul_comm ‖y‖,← abs_of_pos (pow_pos hr0 k),← Real.norm_eq_abs (r^k),← norm_smul,← hy]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← map_sub,show x - y = z by rw [show x = y+z from he]; abel]
  exact (low_powers H hl' s v a hv ha k).trans
    (mul_le_mul_of_nonneg_left (by change ‖z‖ ≤ _; linarith) (by positivity))
end Split

variable {n : ℕ} [NeZero n] {κ h p : ℝ}

/-- Probe the layer transition on a single Fourier spin wave. -/
def response (A : Space (Mom n) →ₗ[ℂ] Space (Mom n)) (χ : Mom n → ℂ) (k : ℕ) :=
  ‖(A^k) (wave χ)‖ / ‖wave χ‖

theorem visible_response (hn : 3 ≤ n) (hr : Regime p (bond κ) (activity κ h))
    {w : Fn (Mom n)} {lam : ℝ} (hw : ∀ x, 0 < w x)
    (he : ∀ x, evolve (step (square n) κ h) w x = lam*w x)
    {S : Spectrum n} (D : Decomposition S (IsingTransition n κ h w)) (q : Mom n) :
    ∃ c : ℝ, 1/3 ≤ c ∧ c ≤ 5/3 ∧ ∀ k : ℕ,
      |response (IsingTransition n κ h w) (D.χ q) k - c * S.rho q ^ k| ≤
        (4*err p (bond κ) (activity κ h))^k := by
  classical
  have H := operator_of_perron hn hr hw he
  have hs := band_of_perron hn hr hw he D
  obtain ⟨d,hd⟩ := D.expansion q
  let F := S.modes.filter (fun i => S.mom i = q)
  let v := fun i => d i • D.vec i
  have hp : S.pick q ∈ F := mem_filter.mpr ⟨S.pick_mem _,S.pick_mom q⟩
  have hv (i) (hi : i ∈ F) :
      IsingTransition n κ h w (v i) = S.val i • v i := by
    unfold v
    rw [map_smul,D.eig i (mem_filter.mp hi).1,smul_comm]
  have hm (i) (hi : i ∈ F.erase (S.pick q)) : i ∈ S.rest := by
    obtain ⟨hi1,hi2⟩ := mem_erase.mp hi
    obtain ⟨hi3,hi4⟩ := mem_filter.mp hi2
    refine mem_sdiff.mpr ⟨hi3,?_⟩
    intro h
    obtain ⟨r,_,rfl⟩ := mem_image.mp h
    exact hi1 (congrArg S.pick ((S.pick_mom r).symm.trans hi4))
  have hx : wave (D.χ q) = v (S.pick q) + ∑ i ∈ F.erase (S.pick q), v i :=
    hd.trans (add_sum_erase _ _ hp).symm
  exact split_residue H hr.strict (F.erase (S.pick q)) v S.val
    (fun i hi => hv i (mem_erase.mp hi).2)
    (fun i hi => ⟨S.nonneg _ (S.rest_subset (hm i hi)),hs.2 i (hm i hi)⟩)
    (hv _ hp) (by linarith [(abs_le.mp (hs.1 q)).1])
    (wave_fixed _ _) (wave_ne (D.unit q)) hx

end Spin

#print axioms Spin.low_powers
#print axioms Spin.split_residue
#print axioms Spin.visible_response
