import SlabUniform
import GlueProbability
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open FieldGlue
variable [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
variable {t : ℕ} {c : ℝ} {f : Mask E}

omit [DecidableEq E] in
theorem charge (a : Config V E) (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    (hl : FieldColor.Local G f t) :
    t * (prob G a * (if (odd G a f).Nonempty then 1 else 0)) ≤
      ∑ x : V, if large G ∅ ∅ x t a then mass G a / G.Z^2 else 0 := by
  have hn := div_nonneg (mass_nonneg G hk hh a) (sq_nonneg G.Z)
  by_cases he : FieldParity.Empty G a
  · by_cases ho : (odd G a f).Nonempty
    · have h₁ := count_sites G a hl he (odd G a f) (Subset.refl _)
      have h₂ : (t:ℝ) ≤ t * ((odd G a f).card:ℝ) :=
        le_mul_of_one_le_right (by positivity) (by exact_mod_cast card_pos.mpr ho)
      rw [prob,ite_eq_left he,ite_eq_left ho,mul_one]
      apply (mul_le_mul_of_nonneg_right (h₂.trans h₁) hn).trans
      rw [sum_mul]
      apply sum_le_sum
      intro x _
      by_cases hx : rep G a x ∈ odd G a f
      · have ha : large G ∅ ∅ x t a := by
          refine ⟨?_,((mem_odd _ _ _ _).mp hx).1.2,odd_size G a hl he hx⟩
          intro u
          simp [he u,signs,source]
        rw [ite_eq_left hx,one_mul,ite_eq_left ha]
      rw [ite_eq_right hx,zero_mul]
      exact ite_nonneg hn le_rfl
    rw [ite_eq_right ho,mul_zero,mul_zero]
    exact sum_nonneg fun _ _ => ite_nonneg hn le_rfl
  rw [prob,ite_eq_right he,zero_mul,mul_zero]
  exact sum_nonneg fun _ _ => ite_nonneg hn le_rfl

theorem seam (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    (hl : FieldColor.Local G f t) (hc : Control G c) :
    0 ≤ 1 - G.coverZ f / G.Z^2 ∧
    t * (1 - G.coverZ f / G.Z^2) ≤ Fintype.card V * exp (1 - c*t) := by
  rw [seam_event]
  refine ⟨sum_nonneg fun a _ => mul_nonneg (nonneg G hk hh a)
    (ite_nonneg zero_le_one le_rfl),?_⟩
  rw [mul_sum]
  apply (sum_le_sum (fun a _ => charge G a hk hh hl)).trans
  rw [sum_comm]
  suffices (∑ x : V, ∑ a, if large G ∅ ∅ x t a then mass G a / G.Z^2 else 0) ≤
      ∑ _ : V, exp (1 - c*t) by simpa using this
  apply sum_le_sum
  intro x _
  rw [←sum_filter,←sum_div]
  exact hc ∅ ∅ x t

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.charge
#print axioms FieldParity.Local.Zero.seam
