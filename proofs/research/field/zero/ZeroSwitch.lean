import GlueSwitchZero
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

theorem signs_set (A B : Finset V) : ∃ D : Finset V, ∀ s, source D s = signs A B s := by
  induction A using Finset.induction_on with
  | empty => exact ⟨B,fun s => by simp [source,signs]⟩
  | @insert i S hi ih =>
    obtain ⟨D,hD⟩ := ih
    have h (s : Spin V) : signs (insert i S) B s = ε (s i) * source D s := by
      rw [hD]
      simp [signs,source,hi,mul_assoc]
    by_cases hs : i ∈ D
    · refine ⟨D.erase i, fun s => ?_⟩
      have ht : source D s = ε (s i) * source (D.erase i) s :=
        (mul_prod_erase D (fun j => ε (s j)) hs).symm
      rw [h,ht,←mul_assoc]
      cases s i <;> simp [ε]
    exact ⟨insert i D,fun s => by rw [h]; simp [source,hs]⟩

theorem reassign (A B T : Finset V) : ∃ D : Finset V, signs D T = signs A B := by
  obtain ⟨C,hC⟩ := signs_set A B
  obtain ⟨D,hD⟩ := signs_set C T
  refine ⟨D,?_⟩
  funext s
  have h : source T s * source T s = 1 := by
    rw [source,←prod_mul_distrib]
    exact prod_eq_one (by intro i _; cases s i <;> norm_num [ε])
  rw [←hC,signs,hD,signs,mul_assoc,h,mul_one]

variable [Fintype V] [Fintype E] (G : Graph V E)

theorem collective {x : V} {a : Config V E} {T : Finset V}
    (he : Even T.card) (hs : T ⊆ block G a x) :
    Pass G a (Graph.untwisted E) (source T) := by
  intro s ht
  have hv : source T s = ∏ _ ∈ T, ε (s x) := by
    apply prod_congr rfl
    intro v hv
    rw [← constant_label G a ht v,(mem_block G a x v).mp (hs hv),constant_label G a ht x]
  rw [base_flux,hv,prod_const]
  cases s x <;> simp [ε,he.neg_one_pow]

def visit (A B : Finset V) (x : V) (T : Finset V) (a : Config V E) :=
  Parity G a (signs A B) ∧ T ⊆ block G a x

theorem visit_bound (hk : ∀ i, 0 ≤ G.K i) (hh : ∀ i, 0 ≤ G.h i)
    (A B : Finset V) (x : V) {T : Finset V} (he : Even T.card) :
    (∑ a ∈ univ.filter (visit G A B x T), mass G a) / G.Z^2 ≤ avg G T := by
  obtain ⟨D,hD⟩ := reassign A B T
  have hs : univ.filter (visit G A B x T) ⊆ univ.filter (pinned G D T) := by
    intro a ha
    obtain ⟨hp,hb⟩ := (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨mem_univ _,hD.symm ▸ hp,collective G he hb⟩
  have hu := sum_le_sum_of_subset_of_nonneg hs (f:=mass G) (fun a _ _ => mass_nonneg G hk hh a)
  rw [pinned_sum] at hu
  have ht : avg G D ≤ 1 :=
    (div_le_one G.Z_pos).mpr ((le_abs_self _).trans (sum_bound G _))
  apply le_trans _ (mul_le_of_le_one_left (gks₁ G hk hh T) ht)
  rw [avg,avg,div_mul_div_comm,←sq]
  exact div_le_div_of_nonneg_right hu (sq_nonneg _)

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.reassign
#print axioms FieldParity.Local.Zero.collective
#print axioms FieldParity.Local.Zero.visit_bound
