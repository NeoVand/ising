import IsingBounds.Uniform
import IsingBounds.ResponseKernel

/-!
# A lower bound on the omitted zero-field pressure tail

The shifted square inequality ties every low-order Fejér square to two
sequences of omitted squares. Summing with the smaller shifted weight
and taking the triangular average gives a bound by the observed response.
-/
noncomputable section
open Filter Topology Finset
namespace IsingBounds

private def tailMass (m : ℕ) := 1 / (2 * ((m:ℝ)+1) * (m+2))

private theorem tailMass_diff (m : ℕ) :
    seriesWeight m 1 = tailMass m - tailMass (m+1) := by
  rw [seriesWeight_one, tailMass, tailMass]
  push_cast
  field_simp
  ring

private theorem tailMass_hasSum (m : ℕ) :
    HasSum (fun i => seriesWeight (i+m) 1) (tailMass m) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i =>
    seriesWeight_nonneg (i+m) ⟨zero_le_one, le_rfl⟩)]
  have hz : Tendsto tailMass atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall (fun i => by unfold tailMass; positivity))
      ?_ (tendsto_natCast_atTop_atTop.const_div_atTop 1)
    filter_upwards [eventually_gt_atTop 0] with i hi
    apply one_div_le_one_div_of_le (by positivity : (0:ℝ) < i)
    nlinarith [Nat.cast_nonneg (α:=ℝ) i]
  have ht := (hz.comp (tendsto_add_atTop_nat m)).const_sub (tailMass m)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards with k
  have he := sum_range_sub' (fun i => tailMass (i+m)) k
  rw [zero_add] at he
  rw [Function.comp_apply, ← he]
  apply sum_congr rfl
  intro i _
  rw [tailMass_diff, show i+1+m = i+m+1 by omega]

private theorem weight_anti : Antitone (fun m => seriesWeight m 1) := by
  intro j k hjk
  dsimp only
  rw [seriesWeight_one, seriesWeight_one]
  gcongr

namespace Stable
variable {b : ℕ → Box} {G : ℕ → ℝ} (s : Stable b G)
include s

theorem D_shift_bound (j k : ℕ) :
    D G k ≤ 2 * (D G j + D G (j+k)) := by
  obtain ⟨L,hL⟩ := (s.stablePrefix (j+k)).exists
  have h : (D G (j+k) - D G j - D G k)^2 ≤ 4 * D G j * D G k := by
    rw [← D_congr hL, ← D_congr (G:=(b L).G) (H:=G) (n:=j)
        (fun i hi => hL i (by omega)),
      ← D_congr (G:=(b L).G) (H:=G) (n:=k) (fun i hi => hL i (by omega))]
    exact D_cross_le (b L).w (b L).angle (b L).w_nonneg (b L).w_sum j k
  have hh : (D G k - (D G j + D G (j+k)))^2 ≤ (D G j + D G (j+k))^2 := by
    nlinarith only [h, sq_nonneg (D G j - D G (j+k))]
  linarith only [le_of_sq_le_sq hh (add_nonneg (s.bounds _).1 (s.bounds _).1)]

variable {p : ℝ} (hp : Tendsto (fun i => seriesPartial G i 1) atTop (𝓝 p))
include hp

theorem fillTail_hasSum (m : ℕ) :
    HasSum (fun i => D G (i+m+2) * seriesWeight (i+m) 1) (fillTail G 0 m 1 - p) := by
  have h := (hasSum_nat_add_iff' m).mpr
    (seriesRaw_hasSum_of_tendsto G ⟨zero_le_one, le_rfl⟩ (fun j => (s.bounds j).1) hp)
  rw [seriesRaw_sum] at h
  convert h using 1
  unfold fillTail
  ring

theorem fillTail_nonneg (m : ℕ) : 0 ≤ fillTail G 0 m 1 - p :=
  (s.fillTail_hasSum hp m).nonneg fun _ => mul_nonneg (s.bounds _).1
    (seriesWeight_nonneg _ ⟨zero_le_one, le_rfl⟩)

omit hp in
theorem fillTail_anti : Antitone (fun n => fillTail G 0 n 1 - p) := by
  apply antitone_nat_of_succ_le
  intro n
  refine sub_le_sub ?_ le_rfl
  rw [← sub_nonpos, fillTail_step]
  exact mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (div_nonneg (s.bounds _).1 (by positivity)))
    (mul_nonneg (by positivity) (seriesWeight_nonneg _ ⟨zero_le_one, le_rfl⟩))


/-- No small-index restriction is needed for the individual square estimate. -/
theorem D_tail_bound {n : ℕ} (hn : 0 < n) (k : ℕ) :
    D G k ≤ 8 * ((n:ℝ)+k) * (n+k+1) * (fillTail G 0 (n-1) 1 - p) := by
  let m := n-1
  have hc : D G k * tailMass (m+k) ≤ 2 *
      ((fillTail G 0 m 1 - p) + (fillTail G 0 (m+k) 1 - p)) := by
    refine hasSum_le ?_ ((tailMass_hasSum (m+k)).mul_left (D G k))
      (((s.fillTail_hasSum hp m).add (s.fillTail_hasSum hp (m+k))).mul_left 2)
    intro i
    have h := mul_le_mul_of_nonneg_right (s.D_shift_bound (i+m+2) k)
      (seriesWeight_nonneg (i+(m+k)) (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one, le_rfl⟩))
    rw [show i+m+2+k = i+(m+k)+2 by omega, mul_assoc, add_mul] at h
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply add_le_add _ le_rfl
    exact mul_le_mul_of_nonneg_left (weight_anti (show i+m ≤ i+(m+k) by omega))
      (s.bounds _).1
  have he : tailMass (m+k) = 1 / (2 * ((n:ℝ)+k) * (n+k+1)) := by
    rw [tailMass, Nat.cast_add, show (m:ℝ) = n-1 by
      rw [show m = n-1 by rfl, Nat.cast_sub hn, Nat.cast_one]]
    ring
  rw [he, mul_one_div] at hc
  have ha : fillTail G 0 (m+k) 1 - p ≤ fillTail G 0 m 1 - p :=
    s.fillTail_anti (Nat.le_add_right m k)
  have hu := (div_le_iff₀ (by positivity)).mp (show D G k / (2 * ((n:ℝ)+k) * (n+k+1)) ≤
    4 * (fillTail G 0 m 1 - p) by linarith only [hc,ha])
  refine hu.trans_eq ?_
  unfold m
  ring

omit s hp in
private theorem affine_triangle (n : ℕ) :
    (∑ j ∈ range (n-1), ((n:ℝ)-(j+1)) * (n+1+3*((j:ℝ)+1))) =
      n * ((n:ℝ)^2-1) := by
  have h (k : ℕ) : D (fun i => (n:ℝ)+1+3*i) k =
      (n+1) * (k:ℝ) * (k-1) + (k:ℝ)^3 := by
    induction k using Nat.twoStepInduction with
    | zero => simp [D]
    | one => simp [D]
    | more k ih ih' =>
      rw [D_recurrence, ih, ih']
      push_cast
      ring
  have e := h n
  simp only [D, Nat.cast_add, Nat.cast_one] at e
  linarith

/-- Nonasymptotic lower bound on the actual upper-truncation error. -/
theorem tail_lower {n : ℕ} (hn : 2 ≤ n) :
    X G n / (32 * (n:ℝ)^2) ≤ fillTail G 0 (n-1) 1 - p := by
  have hn₀ : 0 < n := by omega
  have hp' : (0:ℝ) < n := by positivity
  let E := fillTail G 0 (n-1) 1 - p
  have hE : 0 ≤ E := s.fillTail_nonneg hp (n-1)
  have ht : ∑ j ∈ range (n-1), ((n:ℝ)-(j+1))*D G (j+1) ≤
      8 * n * E * (n * ((n:ℝ)^2-1)) := by
    rw [← affine_triangle, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hj' : (j:ℝ)+1+1 ≤ n := by
      have := mem_range.mp hj
      exact_mod_cast (show j+1+1 ≤ n by omega)
    have hl : ((n:ℝ)+(j+1)) * (n+(j+1)+1) ≤ n * (n+1+3*((j:ℝ)+1)) := by
      nlinarith only [mul_le_mul_of_nonneg_left hj' (by positivity : (0:ℝ) ≤ j+1)]
    have hb := s.D_tail_bound hp hn₀ (j+1)
    rw [Nat.cast_add, Nat.cast_one] at hb
    calc
      _ ≤ (n - ((j:ℝ)+1)) * (8 * (n+(j+1)) * (n+(j+1)+1) * E) :=
        mul_le_mul_of_nonneg_left hb (by linarith)
      _ = (n - ((j:ℝ)+1)) * 8 * E * ((n+(j+1)) * (n+(j+1)+1)) := by ring
      _ ≤ (n - ((j:ℝ)+1)) * 8 * E * (n * (n+1+3*((j:ℝ)+1))) :=
        mul_le_mul_of_nonneg_left hl
          (mul_nonneg (mul_nonneg (by linarith) (by norm_num)) hE)
      _ = _ := by ring
  apply (div_le_iff₀ (by positivity)).mpr
  rw [X]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 4/(n:ℝ)^2)).trans ?_
  change _ ≤ E * _
  field_simp
  nlinarith only [hE]

end Stable
end IsingBounds
