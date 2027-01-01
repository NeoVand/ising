import GlueNetwork
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Strictly positive couplings make the open mass positive on every
connected letter. A walk toggles the source parity one edge at a time. -/
noncomputable section
namespace FieldGlue
open Finset Real FieldParity
open scoped Classical
variable {W A : Type} {N : Net W A} {u v w : W}

inductive Route (N : Net W A) : W → W → Prop
  | zero (w : W) : Route N w w
  | step {u v w : W} (e : A) (h : Route N u v)
      (k : (N.src e = v ∧ N.dst e = w) ∨ (N.dst e = v ∧ N.src e = w)) : Route N u w

theorem Route.stay (h : Route N u v) (x : W → Bool)
    (hx : ∀ e, x (N.src e) = x (N.dst e)) : x u = x v := by
  induction h with
  | zero => rfl
  | step e _ k ih =>
    apply ih.trans
    rcases k with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [← h₁,← h₂,hx]
    · rw [← h₁,← h₂,hx]

variable [Fintype A]

theorem Route.assign (h : Route N u v) :
    ∃ a : A → Bool, pair N (fun e => some (a e)) u v := by
  induction h with
  | zero => exact ⟨fun _ => false,by intro x;simp [bd,sign,phase,ε]⟩
  | @step v w e _ k ih =>
    obtain ⟨a,ha⟩ := ih
    let a' := Function.update a e (!a e)
    refine ⟨a',?_⟩
    intro x
    have hχ : bd N (fun i => some (a' i)) x =
        bd N (fun i => some (a i)) x * ε (gradient N x e) := by
      unfold bd sign
      rw [← prod_erase_mul _ _ (mem_univ e),← prod_erase_mul _ (fun i =>
          phase (some (a i)) (gradient N x i)) (mem_univ e),mul_assoc]
      apply congrArg₂ (· * ·)
      · exact prod_congr rfl (fun i hi => by
          dsimp only
          rw [show a' i = a i from Function.update_of_ne (mem_erase.mp hi).1 _ _])
      · unfold a'
        dsimp only
        rw [Function.update_self]
        cases a e <;> cases gradient N x e <;> norm_num [phase,ε]
    rw [hχ,ha]
    have hg : gradient N x e = xor (x v) (x w) := by
      unfold gradient
      rcases k with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · rw [h₁,h₂]
      · rw [h₁,h₂,Bool.xor_comm]
    rw [hg,← ε_xor]
    simp

theorem c_pos {K : ℝ} (h : 0 < K) (b : Bool) : 0 < c K (some b) := by
  cases b
  · exact sub_pos.mpr (one_lt_cosh.mpr (ne_of_gt (by positivity)))
  · exact sinh_pos_iff.mpr (by positivity)

variable [Fintype W]

theorem openMass_pos (hK : ∀ i, 0 < N.K i) (h : ∀ w, Route N u w) (v : W) :
    0 < openMass N u v := by
  obtain ⟨a,ha⟩ := (h v).assign
  have hc : connects N (fun i => some (a i)) := by
    intro x hx p q
    have he i := hx i (by simp)
    exact ((h p).stay x he).symm.trans ((h q).stay x he)
  unfold openMass
  apply sum_pos'
  · intro b _
    apply ite_nonneg _ le_rfl
    exact div_nonneg (mul_nonneg (prod_nonneg fun i _ => c_nonneg (hK i).le _) (by norm_num))
      (by positivity)
  · refine ⟨fun i => some (a i),mem_univ _,?_⟩
    rw [ite_eq_left (show openState _ _ _ _ from ⟨ha,hc⟩)]
    exact div_pos (mul_pos (prod_pos fun i _ => c_pos (hK i) (a i)) (by norm_num))
      (by positivity)

end FieldGlue
#print axioms FieldGlue.Route.stay
#print axioms FieldGlue.Route.assign
#print axioms FieldGlue.c_pos
#print axioms FieldGlue.openMass_pos

