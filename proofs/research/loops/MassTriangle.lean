import MassBulk
open Finset Filter
open scoped FinsetFamily
noncomputable section
namespace Spin

/-! # Conditioning on the middle spin and positive association -/

variable {T : Type} [DecidableEq T] {u z : ℝ}

theorem conditioned_fkg (G : Net T) (hu : 0 ≤ u) (hz : 0 < z)
    (s : Finset T) (o j : T) {m : Fn T} (hm : 0 ≤ m)
    (hl : ∀ A B, m A * m B ≤ m (A ⊓ B) * m (A ⊔ B)) :
    let a := mean s (gas G u z)
    a (m * single o) * a (m * single j) ≤ a m * a (m * (single o * single j)) := by
  let W := gas G u z * m
  let f := single o
  let g := single j
  have hw : 0 ≤ W := fun A => mul_nonneg (gas_pos G hu hz A).le (hm _)
  have hl' (A B) : W A * W B ≤ W (A ⊓ B) * W (A ⊔ B) := by
    simp only [W,Pi.mul_apply]
    rw [mul_mul_mul_comm,mul_mul_mul_comm (gas _ _ _ (A ⊓ B))]
    exact mul_le_mul (gas_lattice G hu hz _ _) (hl _ _) (mul_nonneg (hm _) (hm _))
      (mul_nonneg (gas_pos _ hu hz _).le (gas_pos _ hu hz _).le)
  have hf : Monotone f := mono_hit _
  have hg : Monotone g := mono_hit _
  have hf0 : 0 ≤ f := by intro A; change 0 ≤ hit {o} A; unfold hit; split <;> norm_num
  have hg0 : 0 ≤ g := by intro A; change 0 ≤ hit {j} A; unfold hit; split <;> norm_num
  have h := four_functions_theorem (W*f) (W*g) W (W*(f*g)) (mul_nonneg hw hf0)
    (mul_nonneg hw hg0) hw (mul_nonneg hw (mul_nonneg hf0 hg0))
    (fun A B => by
      simp only [Pi.mul_apply]
      rw [mul_mul_mul_comm,← mul_assoc (W (A ⊓ B))]
      exact mul_le_mul (hl' A B)
        (mul_le_mul (hf le_sup_left) (hg le_sup_right) (hg0 _) (hf0 _))
        (mul_nonneg (hf0 _) (hg0 _)) (mul_nonneg (hw _) (hw _))) s.powerset s.powerset
  have hi : s.powerset ⊼ s.powerset ⊆ s.powerset := by
    intro C hc
    obtain ⟨A,ha,B,_,rfl⟩ := mem_infs.mp hc
    exact mem_powerset.mpr (le_trans inf_le_left (mem_powerset.mp ha))
  have hj : s.powerset ⊻ s.powerset ⊆ s.powerset := by
    intro C hc
    obtain ⟨A,ha,B,hb,rfl⟩ := mem_sups.mp hc
    exact mem_powerset.mpr (sup_le (mem_powerset.mp ha) (mem_powerset.mp hb))
  have hh : raw s W f * raw s W g ≤ (∑ A ∈ s.powerset,W A) * raw s W (f*g) := by
    exact h.trans (mul_le_mul (sum_le_sum_of_subset_of_nonneg hi fun A _ _ => hw A)
      (sum_le_sum_of_subset_of_nonneg hj fun A _ _ => mul_nonneg (hw _) (mul_nonneg (hf0 _) (hg0 _)))
      (sum_nonneg fun _ _ => mul_nonneg (hw _) (mul_nonneg (hf0 _) (hg0 _)))
      (sum_nonneg fun _ _ => hw _))
  have he (q : Fn T) : raw s (gas G u z) (m*q) = raw s W q := by
    simp only [raw,W,Pi.mul_apply,mul_assoc]
  dsimp only [mean]
  rw [he,he,he,div_mul_div_comm,div_mul_div_comm]
  exact div_le_div_of_nonneg_right hh (mul_nonneg (gas_sum_pos G hu hz s).le (gas_sum_pos G hu hz s).le)

omit [DecidableEq T] in
theorem mean_sub (s : Finset T) (W f g : Fn T) :
    mean s W (f-g) = mean s W f - mean s W g := by
  simp only [mean,raw,Pi.sub_apply,mul_sub,sum_sub_distrib,sub_div]

theorem covariance_triangle (G : Net T) (hu : 0 ≤ u) (hz : 0 < z)
    (s : Finset T) (o i j : T) :
    let C := fun a b => cov s (gas G u z) (single a) (single b)
    C o i * C i j ≤ C i i * C o j := by
  let W := gas G u z
  let b := single i
  have hb : 0 ≤ b := by intro A; change 0 ≤ hit {i} A; unfold hit; split <;> norm_num
  have hc : 0 ≤ 1-b := by
    intro A
    change 0 ≤ 1 - hit {i} A
    unfold hit; split <;> norm_num
  have hm : 0 ≤ mean s W b := le_mean G hu hz s hb
  have hq : mean s W b ≤ 1 := mean_le G hu hz s (fun A => by
    unfold b single hit; split <;> norm_num)
  have h1 := conditioned_fkg G hu hz s o j hb (fun A B => by
    by_cases ha : i ∈ A <;> by_cases hd : i ∈ B <;> simp [b,single,hit,ha,hd])
  have h2 := conditioned_fkg G hu hz s o j hc (fun A B => by
    by_cases ha : i ∈ A <;> by_cases hd : i ∈ B <;> simp [b,single,hit,ha,hd])
  have hii : b*b = b := by funext A; simp [b,single,hit]
  dsimp only at h1 h2
  simp only [sub_mul,one_mul,mean_sub,mean_one G hu hz] at h2
  dsimp only [cov]
  rw [show single i * single i = single i from hii,mul_comm (single o) (single i)]
  unfold W b at *
  linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hq),mul_le_mul_of_nonneg_left h2 hm]

theorem bulk_triangle (G : Net T) (hu : 0 ≤ u) (hz : 0 < z) (o i j : T) :
    bulkCov G u z o i * bulkCov G u z i j ≤ bulkCov G u z i i * bulkCov G u z o j :=
  le_of_tendsto_of_tendsto ((bulk_cov_limit G hu hz o i).mul (bulk_cov_limit G hu hz i j))
    ((bulk_cov_limit G hu hz i i).mul (bulk_cov_limit G hu hz o j))
    (Eventually.of_forall fun s => covariance_triangle G hu hz s o i j)

end Spin

#print axioms Spin.conditioned_fkg
#print axioms Spin.mean_sub
#print axioms Spin.covariance_triangle
#print axioms Spin.bulk_triangle
