import RenewWitnessBlock

/-! The cut event is exactly a monomial covariance, even when
many free components cross the cut. The event is counted once per
configuration. Newman's inequality charges only endpoint pairs. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [dv : DecidableEq V]
  (G : Graph V E) (z : Config V E) {A B : Finset V}

open ConeMass

theorem cut_identity (hd : Disjoint A B) :
    (∑ z : Config V E with Parity G z (source (A ∪ B)) ∧ cutWitness G z B,
      mass G z) / G.Z^2 =
      spinJoint G A B / G.Z - spinSum G A / G.Z * (spinSum G B / G.Z) := by
  have he : source (A ∪ B) = signs A B := by
    funext s
    exact prod_union hd
  rw [FieldParity.covariance,sum_filter,he]
  simp_rw [witness_iff_cut]

theorem cut_witness_bound (hk : ∀ i, 0 ≤ G.K i) (hd : Disjoint A B) :
    (∑ z : Config V E with Parity G z (source (A ∪ B)) ∧ cutWitness G z B,
      mass G z) / G.Z^2 ≤ ∑ u ∈ A, ∑ v ∈ B, G.covariance u v := by
  rw [cut_identity G hd]
  rw [show dv = (fun x y => Classical.propDecidable (x=y)) from Subsingleton.elim _ _]
  let : DecidableEq V := (fun x y => Classical.propDecidable (x=y))
  rw [← ConeMass.bil_linear G A B]
  refine le_trans ?_ (div_le_div_of_nonneg_right (newman G hk A B) (sq_nonneg _))
  have he : spinJoint G A B = ∑ s, G.weight s * (monomial A s * monomial B s) := by
    simp only [spinJoint,mul_assoc]
  rw [he,bil,spinSum,spinSum]
  have hz := G.Z_pos
  apply le_of_eq
  field_simp

theorem cut_event_bound (hk : ∀ i, 0 ≤ G.K i) (hh : ∀ v, 0 ≤ G.h v)
    (hd : Disjoint A B) (P : Config V E → Prop)
    (hw : ∀ z, P z → Parity G z (source (A ∪ B)) ∧ Witness G z B) :
    (∑ z : Config V E with P z, mass G z) / G.Z^2 ≤
      ∑ u ∈ A, ∑ v ∈ B, G.covariance u v := by
  apply le_trans _ (cut_witness_bound G hk hd)
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => mass_nonneg G hk hh z)
  intro z hz
  obtain ⟨hp,hc⟩ := hw z (mem_filter.mp hz).2
  exact mem_filter.mpr ⟨mem_univ _,hp,(witness_iff_cut G z B).mp hc⟩

theorem free_cover_bound (hk : ∀ i, 0 ≤ G.K i) (hh : ∀ v, 0 ≤ G.h v)
    (hd : Disjoint A B) (hb : Odd B.card) :
    (∑ z : Config V E with Parity G z (source (A ∪ B)) ∧
        ∀ v ∈ B, Free G z (rep G z v), mass G z) / G.Z^2 ≤
      ∑ u ∈ A, ∑ v ∈ B, G.covariance u v :=
  by
    apply le_trans _ (cut_witness_bound G hk hd)
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => mass_nonneg G hk hh z)
    intro z hz
    obtain ⟨hp,hc⟩ := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mem_univ _,hp,(witness_iff_cut G z B).mp (witness_cover G z hb hc)⟩

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.cut_identity
#print axioms FieldParity.Local.Zero.cut_witness_bound
#print axioms FieldParity.Local.Zero.cut_event_bound
#print axioms FieldParity.Local.Zero.free_cover_bound
