import GlueCatalogue
/-! Probability and truncation error for the cover event. All terms
are in the unshifted finite two-replica current law. -/
noncomputable section
namespace FieldGlue
open Finset FieldParity IsingCover Real
open scoped Classical
variable {V E I : Type} {R : I → Type} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : Graph V E) (f : Mask E) (D : (Σ i, R i) → V → Bool)

theorem nonneg (hK : ∀ i, 0 ≤ G.K i) (hh : ∀ v, 0 ≤ G.h v) (z : Config V E) :
    0 ≤ prob G z := by
  unfold prob
  exact ite_nonneg (div_nonneg (mass_nonneg G hK hh z) (sq_nonneg _)) le_rfl

variable [DecidableEq E]
theorem seam_event : 1 - G.coverZ f / G.Z^2 =
    ∑ z, prob G z * (if (Local.odd G z f).Nonempty then 1 else 0) := by
  rw [FieldParity.deficit,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro z _
  rw [prob,← div_eq_mul_inv,Local.odd_iff]
  split_ifs <;> simp_all

theorem normalized : ∑ z, prob G z = 1 := by
  have he z : prob G z = (if FieldParity.Empty G z then mass G z else 0) / G.Z^2 := by
    unfold prob
    split <;> simp
  simp_rw [he,div_eq_mul_inv]
  rw [← sum_mul,← div_eq_mul_inv,← partition,div_self (pow_ne_zero _ G.Z_pos.ne')]

def allMass := ∑ z, prob G z * (Local.odd G z f).card
def excluded := ∑ z, prob G z * (omitted G f D z).card

theorem lost (hK : ∀ i, 0 ≤ G.K i) (hh : ∀ v, 0 ≤ G.h v) :
    (∑ z, prob G z * (if (omitted G f D z).Nonempty then 1 else 0)) ≤ excluded G f D := by
  refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (nonneg G hK hh z)
  split
  · rename_i h
    exact_mod_cast card_pos.mpr h
  · exact Nat.cast_nonneg _

variable [Fintype I] [∀ i, Fintype (R i)]
variable {G f D}

theorem mean_split (hd : Function.Injective D) (G : Graph V E) (f : Mask E) :
    allMass G f =
      (∑ i, ∑ r, ∑ z, prob G z * (if has G f D i r z then 1 else 0)) +
      excluded G f D := by
  have h z : prob G z * (Local.odd G z f).card =
      (∑ i, ∑ r, prob G z * (if has G f D i r z then 1 else 0)) +
      prob G z * (omitted G f D z).card := by
    rw [← split_count G f D hd z,Nat.cast_add,mul_add,regularCount]
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_sum]
  unfold allMass excluded
  simp_rw [h]
  rw [sum_add_distrib,sum_comm]
  exact congrArg (fun a => a + _) (sum_congr rfl (fun i _ => sum_comm))

theorem fac_monotone {a b : ℕ} (h : a ≤ b) :
    (a:ℝ)*((a:ℝ)-1) ≤ b*((b:ℝ)-1) := by
  rcases b with _|b
  · have : a = 0 := by omega
    subst a
    exact le_rfl
  have ha : (a:ℝ) ≤ b.succ := by exact_mod_cast h
  have hb : 1 ≤ (b.succ:ℝ) := by exact_mod_cast Nat.succ_pos b
  exact (mul_le_mul_of_nonneg_left (sub_le_sub ha le_rfl) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hb))

def factor (V : Type) [Fintype V] (h : ℝ) (n : ℕ) :=
  2 * Fintype.card V / ((1 + cosh (2*h)^n) * (n:ℝ))

theorem pairs (hd : Function.Injective D) (hK : ∀ i, 0 ≤ G.K i) {h : ℝ} (hp : 0 ≤ h)
    (hh : ∀ v, h ≤ G.h v) {n : ℕ} (hl : FieldColor.Local G f n) (hn : 0 < n) :
    (∑ z, prob G z * ((regularCount G f D z:ℝ) * ((regularCount G f D z:ℝ)-1))) ≤
      factor V h n * allMass G f := by
  apply le_trans _ (Local.pair_bound G hK hp hh hl hn)
  apply sum_le_sum
  intro z _
  have hc := split_count G f D hd z
  exact mul_le_mul_of_nonneg_left (fac_monotone (by omega))
    (nonneg G hK (fun v => hp.trans (hh v)) z)

end FieldGlue
#print axioms FieldGlue.nonneg
#print axioms FieldGlue.seam_event
#print axioms FieldGlue.normalized
#print axioms FieldGlue.lost
#print axioms FieldGlue.mean_split
#print axioms FieldGlue.fac_monotone
#print axioms FieldGlue.pairs

