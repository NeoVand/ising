import BulkBridge

/-! Directional norm on the physical integer lattice. -/
open IsingWind IsingWind.Flat Spin Finset Real Filter
open scoped Topology
noncomputable section
namespace BulkBridge

variable {p u z : ℝ} (hr : Regime p u z)

def length₁ (v : Cubic) := len (atSite v)

theorem length_smul (v : Cubic) (n : ℕ) : length₁ (n • v) = n * length₁ v := by
  simp [length₁,atSite,len,nsmul_eq_mul,Int.natAbs_mul,mul_add]

theorem norm_limit (v : Cubic) :
    Tendsto (fun n : ℕ =>
      -log (half u z (atSite (n • v)) / half u z 0) / n)
      atTop (𝓝 ((physical hr).ξ v)) := by
  have hh := ((physical hr).limit v).add (tendsto_const_div_atTop_nhds_zero_nat (log (half u z 0)))
  rw [add_zero] at hh
  apply hh.congr
  intro n
  change -log (half u z (atSite (n • v))) / n + _ = _
  rw [log_div (positive hr _).ne' (diag hr).ne',neg_sub,sub_div]
  ring

def e₁ : Cubic := ![1,0,0]

theorem on_axis : (physical hr).ξ e₁ = axialMass u z := by
  apply tendsto_nhds_unique (norm_limit hr e₁)
  apply (mass_limit hr).congr
  intro n
  have he : atSite (n • e₁) = axis n := by
    simp [atSite,e₁,axis]
  rw [he,half,half,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

theorem comparison (v : Cubic) :
    length₁ v * log 2 ≤ (physical hr).ξ v ∧
    (physical hr).ξ v ≤ length₁ v * -log (lead p u z/2) := by
  have hq : 0 < lead p u z := lt_of_le_of_lt (by unfold err; positivity) hr.strict
  have hb (n : ℕ) (hn : 0 < n) :
      let a := -log (half u z (atSite (n • v)) / half u z 0) / n
      length₁ v * log 2 ≤ a ∧ a ≤ length₁ v * -log (lead p u z/2) := by
    have hs := sandwich hr (atSite (n • v))
    have hx := log_le_log (pow_pos (half_pos hq) _) ((le_div_iff₀ (diag hr)).mpr hs.1)
    have hy := log_le_log (div_pos (positive hr _) (diag hr)) ((div_le_iff₀ (diag hr)).mpr hs.2)
    have he : len (atSite (n • v)) = n * length₁ v := length_smul v n
    rw [log_pow,he,Nat.cast_mul] at hx
    rw [log_pow,he,Nat.cast_mul,one_div,log_inv] at hy
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    exact ⟨(le_div_iff₀ hn').mpr (by linarith), (div_le_iff₀ hn').mpr (by linarith)⟩
  constructor
  · apply ge_of_tendsto (norm_limit hr v)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn using (hb n hn).1
  apply le_of_tendsto (norm_limit hr v)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn using (hb n hn).2

theorem norm_add (v w : Cubic) :
    (physical hr).ξ (v+w) ≤ (physical hr).ξ v + (physical hr).ξ w := by
  apply le_of_tendsto_of_tendsto ((physical hr).limit (v+w))
    (((physical hr).limit v).add ((physical hr).limit w))
  filter_upwards with n
  have hh := log_le_log (mul_pos ((physical hr).pos (n • v)) ((physical hr).pos (n • w)))
    (((physical hr).super _ _).trans (mul_le_of_le_one_right
      ((physical hr).pos _).le ((physical hr).bound _)))
  rw [log_mul ((physical hr).pos _).ne' ((physical hr).pos _).ne'] at hh
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold Correlation.cost
  rw [smul_add]
  linarith

theorem norm_neg (v : Cubic) : (physical hr).ξ (-v) = (physical hr).ξ v := by
  apply tendsto_nhds_unique (norm_limit hr (-v))
  apply (norm_limit hr v).congr
  intro n
  rw [smul_neg,map_neg,symmetric]

theorem norm_mul (v : Cubic) (m : ℕ) : (physical hr).ξ (m • v) = m * (physical hr).ξ v := by
  by_cases hm : m = 0
  · have hh := comparison hr 0
    simp [hm,length₁,len] at hh ⊢
    exact le_antisymm hh.2 hh.1
  have hi : StrictMono (fun n : ℕ => n*m) := fun _ _ h => Nat.mul_lt_mul_of_pos_right h (by omega)
  apply tendsto_nhds_unique ((physical hr).limit (m • v))
  apply ((((physical hr).limit v).comp hi.tendsto_atTop).const_mul (m:ℝ)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Function.comp_apply,Correlation.cost,smul_smul,Nat.cast_mul]
  field_simp

end BulkBridge

#print axioms BulkBridge.length_smul
#print axioms BulkBridge.norm_limit
#print axioms BulkBridge.on_axis
#print axioms BulkBridge.comparison
#print axioms BulkBridge.norm_add
#print axioms BulkBridge.norm_neg
#print axioms BulkBridge.norm_mul
