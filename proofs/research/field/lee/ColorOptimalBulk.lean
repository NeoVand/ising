import ColorOptimal

/-! A direct bound between any two finite periodic families, with no need
for the second cell to cover the first. Only after estimating two finite
volumes do we take the second period to infinity. -/
noncomputable section
open IsingCover IsingCover.Periodic IsingWind IsingWind.Flat TilePressure
open Real Finset Filter Topology
open scoped Classical
namespace FieldColor

theorem absolute_field (Γ : AddSubgroup Cubic) [Fintype (Cubic ⧸ Γ)]
    [DecidableEq (Cubic ⧸ Γ)] (k : Fin 3 → ℝ) (h : ℝ) :
    pressure Γ axis k |h| = pressure Γ axis k h := by
  rcases le_total 0 h with ha|ha
  · rw [abs_of_nonneg ha]
  · rw [abs_of_nonpos ha]; exact (reflect _ _ h).symm

variable {k h : ℝ} {m n : ℕ}

theorem comparison_cost (Δ : AddSubgroup Cubic) [Δ.FiniteIndex]
    [∀ m, Fintype (Cubic ⧸ family Δ m)] [∀ m, DecidableEq (Cubic ⧸ family Δ m)]
    (hk : 0 ≤ k) (hh : 0 < h) (hn : 0 < n) (hm : n ≤ m) :
    0 ≤ pressure (family Δ m) axis (fun _ => k) h - FieldTower.bulk k h ∧
    pressure (family Δ m) axis (fun _ => k) h - FieldTower.bulk k h ≤
      (3/n)*cost h n := by
  obtain ⟨h₀,ha,hb⟩ := bulk Δ hk hh.ne' (hn.trans_le hm)
  rw [abs_of_pos hh] at ha hb
  refine ⟨h₀,(ha.trans hb).trans ?_⟩
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_left
      (mul_nonneg (by norm_num) (cost_nonneg (hn.trans_le hm) hh))
      (by exact_mod_cast hn : (0:ℝ) < n) (by exact_mod_cast hm : (n:ℝ) ≤ m)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (cost_mono hh hn hm)
      (by norm_num)) (by positivity))

theorem sharp_periodic (Δ Γ : AddSubgroup Cubic) [Δ.FiniteIndex] [Γ.FiniteIndex]
    [∀ m, Fintype (Cubic ⧸ family Δ m)] [∀ m, DecidableEq (Cubic ⧸ family Δ m)]
    [∀ m, Fintype (Cubic ⧸ family Γ m)] [∀ m, DecidableEq (Cubic ⧸ family Γ m)]
    (hk : 0 ≤ k) (hh : h ≠ 0) (hn : 0 < n) (hm : n ≤ m) :
    |pressure (family Δ n) axis (fun _ => k) h - pressure (family Γ m) axis (fun _ => k) h| ≤
      2 * exp (-2*|h|)^n / (n * (1 - exp (-2*|h|))) := by
  have hd (u : ℝ) (hu : 0 < u) :
      |pressure (family Δ n) axis (fun _ => k) u - pressure (family Γ m) axis (fun _ => k) u| ≤
        (3/n) * cost u n := by
    obtain ⟨h₀,h₁⟩ := comparison_cost Δ hk hu hn le_rfl
    obtain ⟨h₂,h₃⟩ := comparison_cost Γ hk hu hn hm
    exact abs_le.2 ⟨by linarith only [h₀,h₃],by linarith only [h₁,h₂]⟩
  have he := sharp_difference hn (sharp_lattice (family Δ n) hk)
    (sharp_lattice (family Γ m) hk) hd (abs_pos.mpr hh)
  rw [absolute_field,absolute_field] at he
  exact he

theorem sharp_bulk (Δ : AddSubgroup Cubic) [Δ.FiniteIndex]
    [∀ m, Fintype (Cubic ⧸ family Δ m)] [∀ m, DecidableEq (Cubic ⧸ family Δ m)]
    (hk : 0 ≤ k) (hh : h ≠ 0) (hn : 0 < n) :
    0 ≤ pressure (family Δ n) axis (fun _ => k) h - FieldTower.bulk k h ∧
    pressure (family Δ n) axis (fun _ => k) h - FieldTower.bulk k h ≤
      2 * exp (-2*|h|)^n / (n * (1 - exp (-2*|h|))) := by
  obtain ⟨P,hb,_,_,hp⟩ := TransferBridge.common_limit k h
  have he := tendsto_nhds_unique hb (FieldTower.converges k h)
  refine ⟨(bulk Δ hk hh hn).1,?_⟩
  rw [←he]
  apply le_of_tendsto ((hp Δ).const_sub _)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (le_abs_self _).trans (sharp_periodic Δ Δ hk hh hn hm)

theorem sharp_cube [NeZero n] (hk : 0 ≤ k) (hh : h ≠ 0) (hn : 3 ≤ n) :
    0 ≤ Spin.cubePressure n k h - FieldTower.bulk k h ∧
    Spin.cubePressure n k h - FieldTower.bulk k h ≤
      2 * exp (-2*|h|)^n / (n * (1 - exp (-2*|h|))) := by
  let : ∀ n, Fintype (Cubic ⧸ family ⊤ n) := vertices ⊤
  have he : pressure (family ⊤ n) axis (fun _ => k) h = Spin.cubePressure n k h :=
    TransferBridge.cube k h hn
  rw [←he]
  exact sharp_bulk ⊤ hk hh (by omega)

end FieldColor
#print axioms FieldColor.absolute_field
#print axioms FieldColor.sharp_periodic
#print axioms FieldColor.sharp_bulk
#print axioms FieldColor.sharp_cube
