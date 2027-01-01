import RenewFlatEntropy

/-! A coupling-independent surface bound for all periodic cubes.
For a doubling in one direction the paired seam costs at most log 2
per transverse site, including in nonnegative field. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}
open FieldTower FieldGlue.Box WindingBand IsingBand
variable {a : ℝ} {t n m r : ℕ}

theorem plane_drop [NeZero t] [NeZero n] [NeZero m]
    (hk : 0 ≤ κ) (hh : 0 ≤ h) (w : Plane n m) {v p q : ℝ}
    (hv : v = t * ((n:ℝ)*m))
    (hf : 1 - (lattice t w κ h).coverZ (FieldGlue.Box.cut t n m) /
      (lattice t w κ h).Z^2 = FieldTower.flux v p q) :
    0 ≤ p - q ∧ 2*t*(p-q) ≤ log 2 := by
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne t))
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hu := nonnegative_seam (lattice t w κ h) (FieldGlue.Box.cut t n m)
    (fun _ => hk) (fun _ => hh)
  rw [hf] at hu
  refine ⟨sub_nonneg.mpr (down (by rw [hv]; positivity) hu),?_⟩
  have he := plane_entropy (t:=t) w κ h
  have hz : 0 < (lattice t w κ h).Z ^ 2 := pow_pos (Graph.Z_pos _) _
  have ht := (one_le_div hz).mpr he
  rw [mul_div_assoc] at ht
  rw [FieldTower.flux,sub_right_inj] at hf
  rw [hf,show (2:ℝ)^(n*m) = exp ((↑(n*m:ℕ):ℝ) * log 2) by
    rw [exp_nat_mul,exp_log (by norm_num)],←exp_add,one_le_exp_iff,hv,Nat.cast_mul] at ht
  apply (mul_le_mul_iff_right₀ (show 0 < (n:ℝ)*m by positivity)).mp
  linarith only [ht]

theorem surface_step (hk : 0 < κ) (hh : 0 ≤ h) (hn : 3 ≤ n) :
    0 ≤ base κ h n - base κ h (2*n) ∧
    2*n * (base κ h n - base κ h (2*n)) ≤ 3*log 2 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨l,S,D⟩ := data_exists hn hk h (physicalGrid n)
  have h₀ := plane_drop (t:=n) hk.le hh (0 : Mom n)
    (v:=(n:ℝ)^3) (p:=base κ h n) (q:=FieldTower.first κ h n) (by ring)
    (by rw [square_deficit hn,D.first])
  have h₁ := plane_drop hk.le hh (0 : Plane n (2*n))
    (by push_cast;ring) (FieldGlue.Box.first hn κ h)
  have h₂ := plane_drop hk.le hh (0 : Plane (2*n) (2*n))
    (by push_cast;ring) (FieldGlue.Box.second hn κ h)
  constructor
  · linarith only [h₀.1,h₁.1,h₂.1]
  linarith only [h₀.2,h₁.2,h₂.2]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.plane_drop
#print axioms FieldParity.Local.Zero.surface_step
