import RenewDropEndpoint
import ZeroFloor

/-! Entropic bound for a two-sheet cover. Agreement of the two spin
patterns at the seam targets makes the paired weight independent of
the sheet switch. Cauchy--Schwarz measures the cost of this event. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}
open FieldTower FieldGlue.Box WindingBand IsingBand
variable {a : ℝ} {t n m r : ℕ}

theorem seam_entropy {V E I : Type} [Fintype V] [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq I]
    (G : Graph V E) (f : Mask E) (u : I → V)
    (hu : ∀ e, f e = true → ∃ i, G.dst e = u i) :
    G.Z ^ 2 ≤ (2:ℝ) ^ Fintype.card I * G.coverZ f := by
  let read (s : IsingCover.Spin V) : I → Bool := fun i => s (u i)
  let B (j : I → Bool) (s : IsingCover.Spin V) := if read s = j then G.weight s else 0
  let T (j : I → Bool) := ∑ s, B j s
  have hz : (∑ j, T j) = G.Z := by
    unfold T
    rw [sum_comm]
    simp [B,Graph.Z]
  have hr : ∀ j, T j ^ 2 = ∑ s : IsingCover.Pair V, B j s.1 * B j s.2 := by
    intro j
    unfold T
    rw [sq,Fintype.sum_mul_sum,Fintype.sum_prod_type]
  have ht : ∑ j, T j ^ 2 ≤ G.coverZ f := by
    simp_rw [hr]
    rw [sum_comm]
    apply sum_le_sum
    intro s _
    have he : (∑ j, B j s.1 * B j s.2) = G.weight s.1 * B (read s.1) s.2 := by
      simp [B,ite_mul,eq_comm]
    rw [he]
    by_cases hs : read s.2 = read s.1
    · rw [show B (read s.1) s.2 = G.weight s.2 from ite_eq_left hs,← G.ordinary_pair s]
      apply le_of_eq
      unfold Graph.coverWeight
      apply congrArg (G.pairFields s * ·)
      apply prod_congr rfl
      intro e _
      cases hf : f e with
      | false => rfl
      | true =>
        obtain ⟨i,hi⟩ := hu e hf
        have h : s.2 (u i) = s.1 (u i) := congrFun hs i
        rw [hi,h]
        rfl
    rw [show B (read s.1) s.2 = 0 from ite_eq_right hs,mul_zero]
    exact (G.coverWeight_pos f s).le
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) T
  simp only [one_mul,hz,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,
    Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h.trans (mul_le_mul_of_nonneg_left ht (by positivity))

theorem plane_entropy [NeZero t] [NeZero n] [NeZero m] (w : Plane n m) (k h : ℝ) :
    (lattice t w k h).Z ^ 2 ≤ (2:ℝ) ^ (n*m) *
      (lattice t w k h).coverZ (FieldGlue.Box.cut t n m) := by
  have hc : Fintype.card (Plane n m) = n*m := by simp [Plane]
  rw [← hc]
  refine seam_entropy (lattice t w k h) (FieldGlue.Box.cut t n m) (fun i : Plane n m => (0,i)) ?_
  rintro ⟨x,j⟩ he
  have ht : j = 0 ∧ x.1+1 = 0 := of_decide_eq_true he
  obtain ⟨hj,hx⟩ := ht
  subst j
  exact ⟨(advance w x 0).2,Prod.ext hx rfl⟩

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.seam_entropy
#print axioms FieldParity.Local.Zero.plane_entropy
