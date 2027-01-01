import SlabTorusPower
import SlabTorusAntipodal
import ZeroComparison

/-! Upper bound on the asymptotic section gap at positive field. A single
strict bulk trial persists on every sufficiently wide cylinder. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open FieldGlue.Box WindingBand IsingBand
open TilePressure (axis)
open scoped Classical Fin.CommRing
variable {κ h b : ℝ} {n : ℕ} [NeZero n]

theorem exceeds_of_covariance {e : Grid n} {l : ℝ} {S : Spectrum n}
    (D : Data κ h e l S) {d : ℕ} {q : ℝ} (hu : exp (-b)^d < q)
    (hs : ∀ᶠ k : ℕ in atTop, q^(2*k) ≤ 2 * WindingBand.deficit κ h (2*(d*k)) (0:Mom n)) :
    ∃ i ∈ S.modes, exp (-b) < S.val i := by
  by_contra! h'
  have hlt : (exp (-b)^d)^2 < q^2 := pow_lt_pow_left₀ hu (by positivity) (by norm_num)
  apply hlt.not_ge
  apply root_test (K:=2*(2*S.modes.card)) (by positivity)
  filter_upwards [hs] with k hk
  rw [←pow_mul]
  apply hk.trans
  apply (mul_le_mul_of_nonneg_left (mode_ceiling D h' (2*(d*k))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  rw [←mul_assoc,←pow_mul,←pow_mul]
  ring_nf

theorem cov_transfer_floor (hk : 0 ≤ κ) (hn : 3 ≤ n)
    {d k : ℕ} (hd : 0 < d) (hk' : 0 < k) {q : ℝ} (hq : 0 ≤ q)
    (hs : ∀ {t : ℕ} [NeZero t], t = d*k+d*k →
      ∀ o : Pt t n n, q ≤ (lattice t (0:Mom n) κ h).covariance
        (torusMove 0 o (d • axis 0)) o) :
    q^(2*k) ≤ 2 * WindingBand.deficit κ h (2*(d*k)) (0:Mom n) := by
  let a := d*k
  let _ : NeZero a := ⟨(Nat.mul_pos hd hk').ne'⟩
  have ht := torus_power hk hq (0:Mom n) (0:Pt (a+a) n n) d (hs rfl) k hk'
  change q^k ≤ (lattice (a+a) (0:Mom n) κ h).covariance
    (torusMove 0 0 (a • axis 0)) 0 at ht
  rw [antipode_site_move] at ht
  change q^(2*k) ≤ 2 * WindingBand.deficit κ h (2*a) (0:Mom n)
  rw [two_mul a,Nat.mul_comm 2 k,pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg hq k) ht 2).trans (Biased.antipodal κ h hn a)

theorem field_obstruction (hk : 0 < κ) (hh : 0 < h)
    (hb : lengthRate hk hh.le (axis 0) < b) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {e : Grid n} {l : ℝ} {S : Spectrum n},
      Data κ h e l S → ∃ i ∈ S.modes, exp (-b) < S.val i := by
  obtain ⟨d,q,L,hd,hq,hL⟩ := field_trial hk hh hb
  filter_upwards [eventually_gt_atTop L,eventually_ge_atTop (3:ℕ)] with n hn hn'
  intro _ e l S D
  apply exceeds_of_covariance D hq
  filter_upwards [eventually_gt_atTop L] with k hk'
  have ha := Nat.le_mul_of_pos_left k hd
  apply cov_transfer_floor hk.le hn' hd (by omega) (le_trans (by positivity) hq.le)
  intro t _ ht
  exact hL (show L < t by omega) hn hn 0

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.cov_transfer_floor
#print axioms FieldParity.Local.Zero.field_obstruction

