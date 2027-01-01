import ZeroDeletion
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

variable (G : Graph V E) (h : V → ℝ)
omit [DecidableEq V] in
theorem path_return {O : E → Prop} {v w : V} (p : ConeMass.Path (profile G h) O v w) :
    ConeMass.Path G O v w := by
  induction p with
  | refl => exact .refl _
  | step e he => exact .step e he
  | symm _ hp => exact hp.symm
  | trans _ _ ha hb => exact ha.trans hb

variable [Fintype V] [Fintype E] [DecidableEq E]

theorem mark_decreases (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    (hu : ∀ v, G.h v ≤ h v) (a : ConeMass.Mark V E) :
    ConeMass.weight (profile G h) a ≤ ConeMass.weight G a := by
  apply mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (ConeMass.tau_nonneg _ _) (tau_decreases G hk hh h hu a.1) 2)
  have hn := ConeMass.raw_nonneg G hk a
  change 0 ≤ internal a.1.card (ConeMass.raw G a)
  unfold internal
  positivity

omit [DecidableEq E] in
theorem free_domination (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    (hu : ∀ v, G.h v ≤ h v) (M : Finset V) (P : ConeMass.Mark V E → Prop) :
    ConeMass.Chart.mass (profile G h) M P ≤ ConeMass.Chart.mass G M P := by
  apply (sum_le_sum (fun a _ => mark_decreases G h hk hh hu a)).trans
  apply sum_le_sum_of_subset_of_nonneg _ (fun a _ _ => ConeMass.weight_nonneg G hk a)
  intro a ha
  obtain ⟨hm,hp⟩ := (mem_filter.mp ha).2
  exact mem_filter.mpr ⟨mem_univ _,⟨hm.marks,hm.contained,
    fun _ hv _ hw => path_return G h (hm.connected _ hv _ hw),hm.source⟩,hp⟩

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.mark_decreases
#print axioms FieldParity.Local.Zero.free_domination
