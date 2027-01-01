import CloseProfile
import Mathlib.Analysis.SpecificLimits.Normed

/-! A genuinely uniform short-memory bound. Only quadratic bounds
on layer populations are needed. No volume factor survives. -/
noncomputable section
namespace FieldGlue.Close
open Finset Real IsingWind.Flat FieldParity.Local
open scoped Classical

def q (h : ℝ) := (cosh (2*h))⁻¹
def series (h : ℝ) := ∑' n : ℕ, ((n:ℝ)^2 + 1) * q h ^ n

theorem q_pos (h : ℝ) : 0 < q h := inv_pos.mpr (cosh_pos _)

theorem q_lt {h : ℝ} (hp : 0 < h) : q h < 1 :=
  inv_lt_one_of_one_lt₀ (one_lt_cosh.mpr (by positivity))

theorem single (x : Cubic) : ((incident {x}).card:ℝ) ≤ 6 := by
  have ht : (incident {x}).card ≤ 6 :=
    card_image_le.trans (by simp)
  exact_mod_cast ht

theorem site (h : ℝ) (x y : Cubic) (d : ℕ) :
    pairCost h {x} {y} d ≤ 144 * q h ^ d := by
  have ht : cost h d ≤ 4 * q h ^ d := by
    have hc := cosh_pos (2*h)
    rw [cost,q,inv_pow,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      ((pow_le_pow_right₀ (one_le_cosh _) (by omega : d ≤ d+1)).trans
        (le_add_of_nonneg_left zero_le_one))
  have hu := cost_pos h d
  have hv := q_pos h
  unfold pairCost
  calc
    _ ≤ 6 * (6 * (4 * q h ^ d)) :=
      mul_le_mul (single _) (mul_le_mul (single _) ht hu.le (by norm_num))
        (by positivity) (by norm_num)
    _ = _ := by ring

def Layers (A : Finset Cubic) (f : Cubic → ℕ) (L : ℝ) :=
  0 ≤ L ∧ ∀ n, ((A.filter (fun u => f u = n)).card:ℝ) ≤ L * ((n:ℝ)^2+1)

theorem Layers.sum {A : Finset Cubic} {f : Cubic → ℕ} {L h : ℝ}
    (H : Layers A f L) (hp : 0 < h) :
    ∑ x ∈ A, q h ^ f x ≤ L * series h := by
  have ht : ‖q h‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos (q_pos h)]; exact q_lt hp
  have hs : Summable (fun n : ℕ => ((n:ℝ)^2+1) * q h ^ n) := by
    simpa only [add_mul,one_mul] using
      (summable_pow_mul_geometric_of_norm_lt_one 2 ht).add
        (summable_geometric_of_norm_lt_one ht)
  have hq := q_pos h
  have hl := mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum (A.image f) (fun _ _ => by positivity)) H.1
  apply le_trans _ hl
  rw [mul_sum,← sum_fiberwise_of_maps_to (t:=A.image f) (g:=f)
    (fun _ hx => mem_image_of_mem f hx) (fun x => q h ^ f x)]
  apply sum_le_sum
  intro n _
  calc
    _ = ∑ _x ∈ A.filter (fun u => f u = n), q h ^ n :=
      sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc L]
      exact mul_le_mul_of_nonneg_right (H.2 n) (by positivity)

variable {A B : Finset Cubic} {h L R : ℝ}

def cone_gap (hp : 0 < h) (a b : ℤ) (hab : a + 2 ≤ b)
    (ha : ∀ x ∈ A, x 0 ≤ a) (hb : ∀ y ∈ B, b ≤ y 0)
    (hL : Layers A (fun x => (a-x 0).toNat) L)
    (hR : Layers B (fun y => (y 0-b).toNat) R) :
    ProfileGap h A B (144 * q h ^ (b-a-2).toNat * ((L * series h) * (R * series h))) := by
  refine ProfileGap.vertical (fun x hx y hy => by have := ha x hx;have := hb y hy;omega) ?_
  have hq := q_pos h
  have hl := hL.sum hp
  have hr := hR.sum hp
  have hu := mul_le_mul hl hr (by positivity) ((show 0 ≤ ∑ x ∈ A, q h ^ (a-x 0).toNat
    by positivity).trans hl)
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [sum_mul,mul_sum]
  apply sum_le_sum
  intro x hx
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro y hy
  have he : (y 0 - x 0 - 2).toNat = (b-a-2).toNat + ((a-x 0).toNat + (y 0-b).toNat) := by
    have := ha x hx
    have := hb y hy
    omega
  apply (site _ _ _ _).trans_eq
  rw [he,pow_add,pow_add,mul_assoc]

def coefficient (h L R : ℝ) :=
  288 * ((L * series h) * (R * series h)) / q h ^ 2

theorem series_nonneg (h : ℝ) : 0 ≤ series h := by
  have := q_pos h
  exact tsum_nonneg fun _ => by positivity

theorem coefficient_nonneg (h : ℝ) (hl : 0 ≤ L) (hr : 0 ≤ R) :
    0 ≤ coefficient h L R := by
  have := series_nonneg h
  unfold coefficient
  positivity

theorem q_pow (h : ℝ) (j : ℕ) :
    q h ^ j = exp (-(2 * speed h * j)) := by
  have he : q h = exp (-log (cosh (2*h))) := by rw [q,exp_neg,exp_log (cosh_pos _)]
  rw [he,← exp_nat_mul,speed]
  congr 1
  ring

def cone_profile (hp : 0 < h) (a b : ℤ) (j : ℕ) (hj : 2 ≤ j)
    (hab : a + j ≤ b) (ha : ∀ x ∈ A, x 0 ≤ a) (hb : ∀ y ∈ B, b ≤ y 0)
    (hL : Layers A (fun x => (a-x 0).toNat) L)
    (hR : Layers B (fun y => (y 0-b).toNat) R) :
    ProfileGap h A B (coefficient h L R * exp (-(2 * speed h * j)) / 2) := by
  let H := cone_gap hp a b (by omega) ha hb hL hR
  refine ⟨H.d,H.apart,H.small.trans ?_⟩
  have hq := q_pos h
  have hv := series_nonneg h
  have hm := mul_nonneg (mul_nonneg hL.1 hv) (mul_nonneg hR.1 hv)
  have ht : q h ^ ((b-a-2).toNat + 2) ≤ q h ^ j :=
    pow_le_pow_of_le_one hq.le (q_lt hp).le (by omega)
  rw [pow_add] at ht
  rw [coefficient,← q_pow]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right ht hm]

end FieldGlue.Close
#print axioms FieldGlue.Close.q_pos
#print axioms FieldGlue.Close.q_lt
#print axioms FieldGlue.Close.single
#print axioms FieldGlue.Close.site
#print axioms FieldGlue.Close.Layers.sum
#print axioms FieldGlue.Close.cone_gap

#print axioms FieldGlue.Close.series_nonneg
#print axioms FieldGlue.Close.coefficient_nonneg
#print axioms FieldGlue.Close.q_pow
#print axioms FieldGlue.Close.cone_profile
