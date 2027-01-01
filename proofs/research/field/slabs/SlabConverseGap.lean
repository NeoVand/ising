import SlabConverseCycle
import CloseMinorOptimal

/-! The unshifted pressure deficit of an even periodic stack controls
a high power of the axial spin moment in any embedded free cube. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingBand Real WindingBand IsingCover FieldGlue.Box
open IsingWind.Flat TilePressure
open scoped Classical Fin.CommRing
variable {κ : ℝ} {n d R k : ℕ} [NeZero n]

theorem antipode_site_move (n t : ℕ) [NeZero n] [NeZero t] :
    torusMove 0 (0:Pt (t+t) n n) (t • axis 0) = antipode_site n t := by
  apply Prod.ext
  · change (0:Fin (t+t)) + ((t • axis 0) 0 : Fin (t+t)) = Fin.natAdd t (0:Fin t)
    simp only [Pi.smul_apply,axis,ite_true,nsmul_eq_mul,mul_one,Int.cast_natCast,zero_add]
    have ht : 0 < t := Nat.pos_of_ne_zero (NeZero.ne _)
    apply Fin.ext
    rw [Fin.val_natCast,Fin.val_natAdd,Fin.val_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
  simp [torusMove,antipode_site,axis,show ((0:Fin n),(0:Fin n)) = (0:Plane n n) from rfl]

theorem antipodal (hk : 0 ≤ κ) (hn : 3 ≤ n) (t : ℕ) [NeZero t] :
    (avg (lattice (t+t) (0:Mom n) κ 0) (pair 0 (antipode_site n t)))^2 ≤
      2 * WindingBand.deficit κ 0 (t+t) (0:Mom n) := by
  let A := transfer n κ ^ t
  have he : Matrix.trace (A*A) = (lattice (t+t) (0:Mom n) κ 0).Z := by
    rw [shift_Z hn,←transfer_trace,pow_add]
  have h4 : Matrix.trace ((A*A)*(A*A)) = shiftedZ κ 0 (2*(t+t)) (0:Mom n) := by
    rw [←transfer_trace,two_mul,pow_add,pow_add]
  have hs (x : Finset (Mom n)) : (sectionSpin x)^2 = 1 := by
    unfold sectionSpin Spin.spin Spin.down
    split <;> norm_num
  have hp : 0 < Matrix.trace (A*A) := he.symm ▸ Graph.Z_pos _
  have hb := minor_optimal A (transfer_power κ t) sectionSpin hs (signed_zero hn hk t) hp
  rw [h4] at hb
  have hz := he.trans (shift_Z hn κ 0 (0:Mom n))
  rw [avg,signed_pair hn,←he,WindingBand.deficit,zero_add,←hz]
  exact hb

theorem segments_two (hk : 0 ≤ κ) (hd : 0 < d) (hR : d ≤ R) (hn : 2*(R+1) < n)
    (hk' : 0 < k) (ht : 2*(d*k) > 2*(R+1)) :
    (momentAt 0 (cubicK κ) (pair (d • axis 0) 0) (cube R))^(2*k) ≤
      2 * WindingBand.deficit κ 0 (2*(d*k)) (0:Mom n) := by
  let _ : NeZero (d*k) := ⟨(Nat.mul_pos hd hk').ne'⟩
  rw [two_mul (d*k)] at ht ⊢
  have ha := concatenate hk hR hn ht (0:Mom n) 0 k
  rw [antipode_site_move] at ha
  rw [Nat.mul_comm 2 k,pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg (local_nonneg _ _ le_rfl (cubic_pos hk) _ _) k)
    ha 2).trans (antipodal hk (by omega) _)

theorem segments (hk : 0 ≤ κ) (hd : 0 < d) (hR : d ≤ R) (hn : 2*(R+1) < n)
    (hk' : 0 < k) (ht : 2*(d*k) > 2*(R+1)) :
    (momentAt 0 (cubicK κ) (pair (d • axis 0) 0) (cube R))^(2*k) ≤
      8 * WindingBand.deficit κ 0 (2*(d*k)) (0:Mom n) := by
  have ht' := segments_two hk hd hR hn hk' ht
  have hp := pow_nonneg (local_nonneg 0 (cubicK κ) le_rfl (cubic_pos hk)
    (pair (d • axis 0) 0) (cube R)) (2*k)
  linarith only [ht',hp]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.antipodal
#print axioms FieldParity.Local.Zero.segments_two
#print axioms FieldParity.Local.Zero.segments

