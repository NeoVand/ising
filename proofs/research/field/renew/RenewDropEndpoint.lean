import RenewDropDoubling

/-! A finite, explicit zero-field pressure enclosure at the exact
axial mass. The bound uses a polynomial prefactor of degree five. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}
open FieldTower FieldGlue.Box WindingBand IsingBand
variable {a : ℝ} {t n m r : ℕ}

theorem pressure_edge (hk : 0 < κ) (hn : 5 ≤ n)
    (hs : (n:ℝ)^2 * seamEnvelope (lengthRate hk (le_refl 0) (axis 0)) n ≤ 1/8) :
    0 ≤ base κ 0 n - FieldTower.bulk κ 0 ∧
    base κ 0 n - FieldTower.bulk κ 0 ≤ 6 * seamEnvelope (lengthRate hk (le_refl 0) (axis 0)) n/n := by
  let d := lengthRate hk (le_refl 0) (axis 0)
  have hd : 0 ≤ d := by simpa [d] using length_lower hk (le_refl 0) (axis 0)
  let u (j : ℕ) := 2^j*n
  let p := base κ 0
  let cost (k : ℕ) := 6 * seamEnvelope d k / k
  have h (j : ℕ) : (u j:ℝ)^2 * seamEnvelope d (u j) ≤ 1/8 ∧
      0 ≤ p n - p (u j) ∧ p n - p (u j) + cost (u j) ≤ cost n := by
    induction j with
    | zero => simpa [u,d] using hs
    | succ j ih =>
      have hu : u (j+1) = 2*u j := by unfold u; rw [pow_succ',mul_assoc]
      rw [hu]
      have hj : 5 ≤ u j := hn.trans (Nat.le_mul_of_pos_left n (by positivity))
      obtain ⟨h₁,h₂,h₃⟩ := ih
      obtain ⟨ht,hb⟩ := edge_double hd (by omega) h₁
      obtain ⟨hl,he⟩ := edge_step hk hj h₁
      change 0 ≤ p (u j) - p (2*u j) at hl
      change p (u j) - p (2*u j) ≤ 3 * seamEnvelope d (u j) / u j at he
      have hc : cost (2*u j) ≤ 3 * seamEnvelope d (u j) / u j := by
        unfold cost
        push_cast
        rw [show 6 * seamEnvelope d (2*u j) / (2*(u j:ℝ)) =
          3 * seamEnvelope d (2*u j) / u j by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num))
          (Nat.cast_nonneg _)
      refine ⟨ht,by linarith only [h₂,hl],?_⟩
      rw [show cost (u j) = 2 * (3 * seamEnvelope d (u j) / u j) by unfold cost; ring] at h₃
      linarith only [hc,he,h₃]
  have ht : Tendsto u atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
    exact fun j => Nat.le_mul_of_pos_right _ (by omega)
  have hl := ((converges κ 0).comp ht).const_sub (p n)
  refine ⟨ge_of_tendsto hl (Eventually.of_forall fun j => (h j).2.1),?_⟩
  apply le_of_tendsto hl
  exact Eventually.of_forall fun j => (le_add_of_nonneg_right
    (show 0 ≤ cost (u j) by unfold cost seamEnvelope; positivity)).trans (h j).2.2

theorem pressure_endpoint (hk : 0 < κ) (hm : 0 < lengthRate hk (le_refl 0) (axis 0)) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ base κ 0 n - FieldTower.bulk κ 0 ∧
      base κ 0 n - FieldTower.bulk κ 0 ≤ 1176 * exp (4*lengthRate hk (le_refl 0) (axis 0)) *
        (n:ℝ)^5 * exp (-lengthRate hk (le_refl 0) (axis 0) * n) := by
  let d := lengthRate hk (le_refl 0) (axis 0)
  filter_upwards [eventually_ge_atTop (5:ℕ),IsingTower.absorb (C:=8*196*exp (4*d)) hm 8]
    with n hn hu
  simp only [IsingTower.scale,neg_zero,zero_mul,exp_zero] at hu
  have hs : (n:ℝ)^2 * seamEnvelope d n ≤ 1/8 := by
    unfold seamEnvelope
    unfold d at *
    linarith only [hu]
  obtain ⟨hl,hb⟩ := pressure_edge hk hn hs
  refine ⟨hl,hb.trans_eq ?_⟩
  have h : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [div_eq_iff h.ne',seamEnvelope]
  ring

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.pressure_edge
#print axioms FieldParity.Local.Zero.pressure_endpoint
