import ZeroWeak
import SlabUniform
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

variable [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E) {d : ℝ}

theorem positive_control (hk : ∀ e, 0 ≤ G.K e) (hd : 0 < d) (hh : ∀ v, d ≤ G.h v) :
    Control G (log (cosh (2*d))) := by
  intro U W x s
  have hz := G.Z_pos
  have hc := cosh_pos (2*d)
  apply (div_le_div_of_nonneg_right (large_le G hk hd.le hh U W x s) (sq_nonneg _)).trans
  rw [exp_sub,mul_comm (log _),exp_nat_mul,exp_log hc]
  have h₂ : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  apply le_trans _ (div_le_div_of_nonneg_right h₂ (by positivity : 0 ≤ cosh (2*d)^s))
  rw [div_right_comm,mul_div_cancel_right₀ _ (by positivity : G.Z^2 ≠ 0)]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

theorem Control.reduce {a b : ℝ} (ht : Control G a) (hb : b ≤ a) : Control G b :=
  fun U W x s => (ht U W x s).trans (exp_le_exp.mpr (sub_le_sub_left
    (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)) _))

/-- Uniform in h, the size and boundary conditions, all bond dilutions,
both source sets, and every root. Only the contraction radius matters. -/
theorem bridge (R : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : Graph V E) (B : Net V), (∀ v, G.h v = 0) → Growth G B → contraction G B R →
      ∀ (k : E → ℝ), (∀ e, 0 ≤ k e) → (∀ e, k e ≤ G.K e) →
      ∀ h : ℝ, 0 ≤ h → Control (liftH (weaken G k) h) c := by
  obtain ⟨n,a,ha,hq,hs⟩ := scales R
  obtain ⟨d,hd,hint⟩ := interval R ha
  have hb : 0 < bound (n*R+1) := by unfold bound; positivity
  let p := 1 / (2*(bound (n*R+1):ℝ))
  have hp : 0 < p := by unfold p; positivity
  have hl : 0 < log (cosh (2*d)) := log_pos (one_lt_cosh.mpr (by positivity))
  refine ⟨min p (log (cosh (2*d))),lt_min hp hl,?_⟩
  intro V E _ _ _ ed F B hh hg ht k hk hw h h₀
  let J := liftH (weaken F k) h
  rcases lt_or_ge h d with h₁|h₁
  · apply Control.reduce J _ (min_le_left _ _)
    intro U W x s
    unfold p
    rw [div_mul_eq_mul_div,one_mul]
    rw [show ed = (fun u v : E => Classical.propDecidable (u = v)) from Subsingleton.elim _ _]
    exact tail J hk (fun _ => h₀) ((thin F k hk hw hg).chart (n*R)) hb (sq_nonneg a)
      (attenuate F k hk hw hh hg ht h₀ ha hq (hint h h₀ h₁)) hs U W x s
  exact Control.reduce J (positive_control J hk hd (fun _ => h₁)) (min_le_right _ _)

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.positive_control
#print axioms FieldParity.Local.Zero.Control.reduce
#print axioms FieldParity.Local.Zero.bridge
