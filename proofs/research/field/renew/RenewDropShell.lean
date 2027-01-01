import RenewDrop
import RenewSharpLimit

/-! A single shell, as large as the box allows, retains the
endpoint exponential rate. No spectral asymptotics are required. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}
open FieldTower FieldGlue.Box WindingBand IsingBand
variable {a : ℝ} {t n m r : ℕ}

theorem contact_shell [NeZero t] [NeZero n] [NeZero m] (hk : 0 < κ)
    (ht : 2*(r+2) < t) (hn : 2*(r+2) < n) (hm : 2*(r+2) < m) (w : Plane n m)
    (x y : Pt t n m) (hx : x.1.val = 0) (hy : y.1.val = t/2) :
    avg (lattice t w κ 0) (pair x y) ≤ ∑ z ∈ shell r, test κ r z := by
  let P := periodic κ w (show 2 < t by omega) (show 2 < n by omega) (show 2 < m by omega)
  have he : P.clear (r+2) := periodic_clear κ w ht hn hm (by omega) (by omega) (by omega)
  have hs : (∑ z ∈ shell r, test κ r z) = exp (-shellEstimate κ r * (↑r+1)) := by
    rw [shellEstimate,←neg_div,neg_neg,div_mul_cancel₀ _ (by positivity),
      exp_log (shell_positive hk r)]
  obtain ⟨f,hf,hc,hu⟩ := weighted_contract hk.le (fun _ => rfl) (fun _ => hk.le)
    P.growth (P.decode he) hs.le x
  have hz : y ∉ P.balls (r+1) x := by
    intro h
    obtain ⟨u,hu,hv⟩ := P.inside.mp h
    have ha := half_far w x y hx hy u hv
    rw [cube_mem,radius] at hu
    omega
  rw [hs]
  apply (hu y hz).trans
  apply le_trans _ hc
  exact sum_le_sum fun z _ => mul_le_of_le_one_right (hf z)
    ((div_le_one (lattice t w κ 0).Z_pos).mpr ((le_abs_self _).trans (sum_bound _ _)))

theorem seam_shell [NeZero t] [NeZero n] [NeZero m] (hk : 0 < κ)
    (ht : 2*(r+2) < t) (hn : 2*(r+2) < n) (hm : 2*(r+2) < m)
    (hs : (n:ℝ)*m ≤ 4*(t:ℝ)^2) (w : Plane n m) :
    0 ≤ 1 - (lattice t w κ 0).coverZ (FieldGlue.Box.cut t n m) / (lattice t w κ 0).Z^2 ∧
    (t:ℝ) * (1 - (lattice t w κ 0).coverZ (FieldGlue.Box.cut t n m) /
      (lattice t w κ 0).Z^2) ≤ t * ((n:ℝ)*m) *
        (4 * (t:ℝ)^2 * (∑ z ∈ shell r, test κ r z)^2) := by
  constructor
  · rw [FieldGlue.seam_event]
    exact sum_nonneg fun z _ => mul_nonneg (FieldGlue.nonneg _ (fun _ => hk.le)
      (fun _ => le_rfl) z) (ite_nonneg zero_le_one le_rfl)
  let F := lattice t w κ 0
  let I := Plane n m × Plane n m
  let x : I → Pt t n m := fun i => (0,i.1)
  let y : I → Pt t n m := fun i => (⟨t/2,by omega⟩,i.2)
  have hu := squares F (fun _ => hk.le) (fun _ => le_rfl) (f:=FieldGlue.Box.cut t n m) x y
    (fun a he ho => by
      obtain ⟨⟨i,v⟩,⟨j,u⟩,hi,hj,hv⟩ := half_cross w a he ho
      have h₁ : i = 0 := Fin.ext hi
      have h₂ : j = ⟨t/2,by omega⟩ := Fin.ext hj
      rw [h₁,h₂] at hv
      exact ⟨(v,u),hv⟩)
    (fun i => contact_shell hk ht hn hm w (x i) (y i) rfl rfl)
  rw [show Fintype.card I = (n*m)^2 by simp [I,Plane,sq],Nat.cast_pow,Nat.cast_mul] at hu
  rw [mul_assoc (t:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply hu.trans
  rw [sq ((n:ℝ)*m),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (sq_nonneg _)) (by positivity)

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.contact_shell
#print axioms FieldParity.Local.Zero.seam_shell
