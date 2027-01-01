import ZeroDrop
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open FieldTower WindingBand IsingBand
variable {κ : ℝ} {n : ℕ}

theorem nonnegative_seam {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph V E) (f : Mask E) (hk : ∀ i, 0 ≤ G.K i) (hh : ∀ v, 0 ≤ G.h v) :
    0 ≤ 1 - G.coverZ f / G.Z^2 := by
  rw [FieldGlue.seam_event]
  exact sum_nonneg fun a _ => mul_nonneg (FieldGlue.nonneg G hk hh a)
    (ite_nonneg zero_le_one le_rfl)

theorem down {v p q : ℝ} (hv : 0 < v) (hf : 0 ≤ FieldTower.flux v p q) :
    q ≤ p := by
  have hb := add_one_le_exp (-(2*v*(p-q)))
  rw [FieldTower.flux] at hf
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by linarith : 0 ≤ 2*v*(p-q)) (by positivity))

theorem descent (hk : 0 < κ) (hn : 3 ≤ n) :
    base κ 0 (2*n) ≤ first κ 0 n ∧ first κ 0 n ≤ base κ 0 n := by
  have : NeZero n := ⟨by omega⟩
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h₁ := nonnegative_seam (FieldGlue.Box.lattice n (0:FieldGlue.Box.Plane n (2*n)) κ 0)
    (FieldGlue.Box.cut n n (2*n)) (fun _ => hk.le) (fun _ => le_rfl)
  have h₂ := nonnegative_seam (FieldGlue.Box.lattice n (0:FieldGlue.Box.Plane (2*n) (2*n)) κ 0)
    (FieldGlue.Box.cut n (2*n) (2*n)) (fun _ => hk.le) (fun _ => le_rfl)
  rw [FieldGlue.Box.first hn] at h₁
  rw [FieldGlue.Box.second hn] at h₂
  have h₀ := nonnegative_seam (FieldGlue.Box.lattice n (0:Mom n) κ 0)
    (FieldGlue.Box.cut n n n) (fun _ => hk.le) (fun _ => le_rfl)
  obtain ⟨l,S,D⟩ := data_exists hn hk 0 (physicalGrid n)
  rw [FieldGlue.Box.square_deficit hn,←D.first] at h₀
  exact ⟨(down (by positivity) h₂).trans (down (by positivity) h₁),down (by positivity) h₀⟩

theorem first_bulk (hk : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, FieldTower.bulk κ 0 ≤ first κ 0 n := by
  have ht := (converges κ 0).neg
  have hd : ∀ᶠ n in atTop, -base κ 0 n ≤ -base κ 0 (2*n) := by
    filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
    exact neg_le_neg ((descent hk hn).1.trans (descent hk hn).2)
  have h2 : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by decide : 0 < 2)) tendsto_id
  filter_upwards [h2.eventually (IsingTower.dyadic ht hd),eventually_ge_atTop (3:ℕ)] with n h hn
  exact (neg_le_neg_iff.mp h).trans (descent hk hn).1

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.nonnegative_seam
#print axioms FieldParity.Local.Zero.down
#print axioms FieldParity.Local.Zero.descent
#print axioms FieldParity.Local.Zero.first_bulk
