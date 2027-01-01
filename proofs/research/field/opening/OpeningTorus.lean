import OpeningMark

/-! From the physical odd roots omitted by a shape catalogue to the
actual expectation used in the transfer calculation. -/
noncomputable section
namespace Opening
open FieldGlue Finset IsingCover FieldParity Filter IsingTower
open scoped Classical
variable {V E X Y : Type} [Fintype V] [Fintype E] [DecidableEq V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [PseudoMetricSpace Y]
  {κ D L ρ C m c : ℝ} {H n : ℕ} {I J : Type} {U : I → Type}
  {G : Graph V E} {f : Mask E} {T : (Σ i, U i) → V → Bool}
  {R : J → Entry V E X Y κ D L ρ C m c H n} {S : Finset J}
  {drop : Config V E → Finset V} {M : J → StateOn E → Config V E → Prop}

structure Atlas (G : Graph V E) (f : Mask E) (T : (Σ i, U i) → V → Bool)
    (S : Finset J) (R : J → Entry V E X Y κ D L ρ C m c H n)
    (drop : Config V E → Finset V) (M : J → StateOn E → Config V E → Prop) : Prop where
  graph : ∀ i ∈ S, (R i).G = G
  physical : ∀ i ∈ S, ∀ b ∈ (R i).I, Nonempty (Submark G κ (R i).τ (R i).u b (M i b))
  cover : ∀ z r, r ∈ Local.odd G z f → r ∈ drop z ∨ ∃ i ∈ S, ∃ b ∈ (R i).I,
    M i b z ∧ rep G z (R i).u = r
  lists : ∀ i ∈ S, ∀ b ∈ (R i).I,
    Regular (R i).G b (R i).u (R i).f (R i).p (R i).z (R i).w (R i).d n
      (R i).r (R i).γ (R i).B (R i).k (R i).cap →
      ∃ j, shape G b (R i).u = T j

theorem Atlas.card (A : Atlas G f T S R drop M) (z : Config V E) :
    ((omitted G f T z).card:ℝ) ≤ ((drop z).card:ℝ) + tally S R M z := by
  let Rz i := rep G z (R i).u
  let P i := ∃ b ∈ (R i).irregular, M i b z
  let F := S.filter P
  have hi : omitted G f T z ⊆ drop z ∪ F.image Rz := by
    intro r hr
    obtain ⟨hodd,hno⟩ := mem_filter.mp hr
    rcases A.cover z r hodd with hd|⟨i,hi,b,hb,hm,hz⟩
    · exact mem_union_left _ hd
    obtain ⟨a⟩ := A.physical i hi b hb
    have he : b ∈ (R i).irregular := by
      apply mem_filter.mpr
      refine ⟨hb,fun h => ?_⟩
      obtain ⟨j,hj⟩ := A.lists i hi b hb h
      exact hno ⟨j,by rw [← hz,a.set hm,hj]⟩
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,b,he,hm⟩,hz⟩)
  have hc := (card_le_card hi).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  have hb : ((omitted G f T z).card:ℝ) ≤ ((drop z).card:ℝ) + (F.card:ℝ) := by exact_mod_cast hc
  apply hb.trans
  apply add_le_add le_rfl
  rw [show (F.card:ℝ) = ∑ _i ∈ F, (1:ℝ) by simp]
  unfold F
  rw [sum_filter]
  apply sum_le_sum
  intro i _
  let t b : ℝ := if M i b z then 1 else 0
  have hp b (_ : b ∈ (R i).irregular) : 0 ≤ t b := by unfold t; split <;> simp
  split
  · rename_i hh
    obtain ⟨b,hb,hm⟩ := hh
    have h := single_le_sum hp hb
    rw [show t b = 1 by simp [t,hm]] at h
    exact h
  exact sum_nonneg hp

end Opening
#print axioms Opening.Atlas.card
