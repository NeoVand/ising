import ZeroResults
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

variable [Fintype V] [Fintype E] [DecidableEq E]
variable {κ b : ℝ} {r : ℕ}

def fast (κ b : ℝ) (r : ℕ) := (∑ z ∈ shell r, test κ r z) ≤ exp (-b * (↑r+1))

theorem remote {G : Graph V E} {B : Net V}
    (hk : 0 ≤ κ) (hh : ∀ v, G.h v = 0) (hK : ∀ i, 0 ≤ G.K i)
    (hg : Growth G B) (P : ∀ x, Nonempty (Chart G κ B r x))
    (hb : 0 ≤ b) (hf : fast κ b r) (j : ℕ) (x z : V) (hz : z ∉ B j x) :
    avg G (pair x z) ≤ exp (b * ((r:ℝ)+1-j)) := by
  induction j using Nat.strong_induction_on generalizing x with
  | h j ih =>
    by_cases h : j < r+1
    · have hu : (j:ℝ) ≤ (r:ℝ)+1 := by exact_mod_cast h.le
      apply le_trans _ (one_le_exp_iff.mpr (mul_nonneg hb (sub_nonneg.mpr hu)))
      exact (div_le_one G.Z_pos).mpr ((le_abs_self _).trans (sum_bound G _))
    have ht := le_of_not_gt h
    let d := j-(r+1)
    have hd : r+1+d = j := Nat.add_sub_of_le ht
    have hd' : (r:ℝ)+1+d = j := by exact_mod_cast hd
    obtain ⟨w,hw,hc,ha⟩ := weighted_contract hk hh hK hg P hf x
    apply (ha z (fun hz' => hz (hg.nested x _ _ ht hz'))).trans
    apply le_trans _ ((mul_le_mul_of_nonneg_right hc
      (exp_pos (b*((r:ℝ)+1-d))).le).trans_eq (by
        rw [←exp_add]
        congr 1
        rw [←hd']
        ring))
    rw [sum_mul]
    apply sum_le_sum
    intro y hy
    apply mul_le_mul_of_nonneg_left _ (hw y)
    apply ih d (by omega) y
    exact fun hz' => hz (hd ▸ hg.add hy hz')

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.remote
