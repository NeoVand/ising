import RenewProfile

/-! A bound for inserting just one remote letter suffices. Summing
the loss telescopes in the actual geometric height, not the number
of histories. -/
noncomputable section
open Finset Real IsingBand WindingBand IsingCyclic Filter Topology
open scoped Classical
namespace FieldParity.Local.Renew
variable {p : Pole.Law} {a c m κ h : ℝ}
variable {A : Type} {B : ℕ} (E : Alphabet A B)
namespace Alphabet
variable {D : ℝ}

def insertion (D a : ℝ) := ∀ z w x,
  E.ψ (z::w) x ≤ exp (D * rate (2*a) (w.map E.height).sum) * E.ψ w x

theorem suffix_of_insertion (hd : 0 ≤ D) (ha : 0 < a) (H : E.insertion D a) :
    E.Loss (D / (1-exp (-(2*a)))) a := by
  let K := D / (1-exp (-(2*a)))
  have h0 : 0 < 1 - exp (-(2*a)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hk : 0 ≤ K := div_nonneg hd h0.le
  have hc (n : ℕ) :
      D * rate (2*a) n = K * (rate (2*a) n - rate (2*a) (n+1)) := by
    rw [rate,rate,Nat.cast_succ,mul_add,mul_one,exp_add]
    unfold K
    field_simp
  intro w x j
  have haux (v : List A) (hj : j ≤ v.length) :
      log (E.ψ v x) - log (E.ψ (last v j) x) ≤
        K * (rate (2*a) j - rate (2*a) v.length) := by
    induction v with
    | nil =>
      obtain rfl : j = 0 := by simpa using hj
      simp [last]
    | cons z v ih =>
      by_cases hl : j ≤ v.length
      · have hb := log_le_log (E.pos _ _) (H z v x)
        rw [log_mul (exp_pos _).ne' (E.pos _ _).ne',log_exp] at hb
        have he : last (z::v) j = last v j := by
          simp only [last,List.length_cons,show v.length+1-j = v.length-j+1 by omega,
            List.drop_succ_cons]
        have hrate : rate (2*a) (v.map E.height).sum ≤ rate (2*a) v.length :=
          exp_le_exp.mpr (mul_le_mul_of_nonpos_left
            (Nat.cast_le.mpr (length_le _ E.advance v)) (by linarith))
        rw [he,List.length_cons]
        linarith only [ih hl,hb,mul_le_mul_of_nonneg_left hrate hd,hc v.length]
      have he : j = (z::v).length := by simp only [List.length_cons] at *; omega
      rw [he]
      simp [last]
  change exp (-K * exp (-(2*a*j))) * E.ψ w x ≤ E.ψ (last w j) x
  rw [← log_le_log_iff (mul_pos (exp_pos _) (E.pos _ _)) (E.pos _ _),
    log_mul (exp_pos _).ne' (E.pos _ _).ne',log_exp,← neg_mul]
  by_cases hj : j ≤ w.length
  · have hh := haux w hj
    have hsmall := mul_nonneg hk (rate_pos (2*a) w.length).le
    unfold rate at hh hsmall
    linarith
  rw [last,Nat.sub_eq_zero_of_le (not_le.mp hj).le,List.drop_zero]
  linarith [mul_nonneg hk (exp_pos (-(2*a)*j)).le]

end Alphabet
end FieldParity.Local.Renew
#print axioms FieldParity.Local.Renew.Alphabet.suffix_of_insertion
