import ZeroDiscount
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

variable [Fintype V] [Fintype E] (G : Graph V E)

theorem mark_penalty (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    (h : V → ℝ) (hu : ∀ v, G.h v ≤ h v) (a : ConeMass.Mark V E) {q : ℝ}
    (he : (exterior G h a.1).Z / (profile G h).Z ≤ q) :
    ConeMass.weight (profile G h) a ≤ q^2 * ConeMass.weight G a := by
  have hm := (discount G hk hh h hu a.1).trans
    (mul_le_mul_of_nonneg_right he (ConeMass.tau_nonneg G _))
  have hn := ConeMass.raw_nonneg G hk a
  have ht : 0 ≤ internal a.1.card (ConeMass.raw G a) := by unfold internal; positivity
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (ConeMass.tau_nonneg _ _) hm 2) ht).trans_eq
  rw [mul_pow,ConeMass.weight]
  ring

theorem source_penalty (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    (h : V → ℝ) (hu : ∀ v, G.h v ≤ h v) (M : Finset V) (P : ConeMass.Mark V E → Prop)
    {q : ℝ} (he : ∀ a : ConeMass.Mark V E, P a →
      (exterior G h a.1).Z / (profile G h).Z ≤ q) :
    ConeMass.Chart.mass (profile G h) M P ≤ q^2 * ConeMass.Chart.mass G M P := by
  unfold ConeMass.Chart.mass
  rw [mul_sum]
  apply le_trans (sum_le_sum fun a ha => mark_penalty G hk hh h hu a
    (he a (mem_filter.mp ha).2.2))
  apply sum_le_sum_of_subset_of_nonneg _
    (fun a _ _ => mul_nonneg (sq_nonneg _) (ConeMass.weight_nonneg G hk a))
  intro a ha
  obtain ⟨hm,hp⟩ := (mem_filter.mp ha).2
  exact mem_filter.mpr ⟨mem_univ _,⟨hm.marks,hm.contained,
    fun _ hv _ hw => path_return G h (hm.connected _ hv _ hw),hm.source⟩,hp⟩

theorem field_penalty {a b : ℝ} (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, G.h v = a)
    (ha : 0 ≤ a) (hab : a ≤ b) (M : Finset V) (P : ConeMass.Mark V E → Prop)
    {t : ℕ} (ht : ∀ z, P z → t ≤ z.1.card) :
    ConeMass.Chart.mass (profile G (fun _ => b)) M P ≤
      ((cosh a/cosh b)^t)^2 * ConeMass.Chart.mass G M P := by
  have hu (v : V) : 0 ≤ G.h v := ha.trans_eq (hh v).symm
  have hv (v : V) : G.h v ≤ b := (hh v).trans_le hab
  apply source_penalty G hk hu _ hv
  intro z hz
  apply (discount_product G hk hu (fun _ => b) hv z.1).trans
  simp only [hh,prod_const]
  have he := cosh_le_cosh.mpr (show |a| ≤ |b| by
    rw [abs_of_nonneg ha,abs_of_nonneg (ha.trans hab)]; exact hab)
  exact pow_le_pow_of_le_one (div_nonneg (cosh_pos _).le (cosh_pos _).le)
    ((div_le_one (cosh_pos _)).mpr he) (ht z hz)

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.mark_penalty
#print axioms FieldParity.Local.Zero.source_penalty
#print axioms FieldParity.Local.Zero.field_penalty
