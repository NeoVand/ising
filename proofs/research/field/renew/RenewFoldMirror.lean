import RenewSharp
import SlabConverseJoin

/-! Reorientation of the free cube, including its fields and marks.
Every signed face can be carried to the positive first face. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}
variable {r : ℕ}
open Slabs (mir reflect orient orient_weights reflected)

theorem reorder_cube (σ : Equiv.Perm (Fin 3)) {x : Cubic} (hx : x ∈ cube r) :
    reorder σ x ∈ cube r := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hx
  exact mem_Icc.mpr ⟨fun i => hl (σ i),fun i => hu (σ i)⟩

theorem mirror_cube {x : Cubic} (hx : x ∈ cube r) : mir x ∈ cube r := by
  change reflect x ∈ cube r
  simpa [cube_mem,radius,reflect] using hx

theorem reorder_test (σ : Equiv.Perm (Fin 3)) (x : Cubic) :
    test κ r x = test κ r (reorder σ x) := by
  let e := (reorder σ).toEmbedding
  have hc : (cube (r+1)).map e = cube (r+1) := by
    refine eq_of_subset_of_card_le ?_ (by simp)
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    exact reorder_cube σ hu
  have h0 : reorder σ 0 = 0 := rfl
  have he : (pair x 0).map e = pair (reorder σ x) 0 := by
    rw [show pair (reorder σ x) 0 = pair (reorder σ x) (reorder σ 0) by rw [h0]]
    by_cases hx : x = 0 <;> simp [pair,hx,e]
  unfold test
  rw [moment_map 0 e (reorder_bonds κ σ),hc,he]

theorem mirror_test (x : Cubic) : test κ r x = test κ r (mir x) := by
  have hc : (cube (r+1)).map mir.toEmbedding = cube (r+1) := by
    refine eq_of_subset_of_card_le ?_ (by simp)
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    exact mirror_cube hu
  have h0 : mir 0 = 0 := by change reflect 0 = 0; ext i; simp [reflect]
  have he : (pair x 0).map mir.toEmbedding = pair (mir x) 0 := by
    rw [show pair (mir x) 0 = pair (mir x) (mir 0) by rw [h0]]
    by_cases hx : x = 0 <;> simp [pair,hx]
  have hw (D Λ : Finset Cubic) : momentAt 0 (cubicK κ) D Λ =
      momentAt 0 (cubicK κ) (D.map mir.toEmbedding) (Λ.map mir.toEmbedding) := by
    have hq : momentAt 0 (cubicK κ) D Λ = momentAt 0 (orient κ) D Λ := by
      unfold momentAt avg spinSum Graph.Z
      simp_rw [orient_weights]
    rw [hq]
    unfold momentAt
    by_cases ha : D ⊆ Λ
    · rw [ite_eq_left ha,ite_eq_left (map_subset_map.mpr ha),← boxImage_sites]
      unfold boxNet
      rw [restrict_avg (boxImage mir.toEmbedding Λ) 0 (boxK (orient κ) Λ)
        (boxK (cubicK κ) (Λ.map mir.toEmbedding)) (fun u v => reflected κ u.val v.val),
        boxImage_links,all_on]
    rw [ite_eq_right ha,ite_eq_right (mt map_subset_map.mp ha)]
  unfold test
  rw [hw,hc,he]

theorem forward_mark {z : Cubic} (hz : z ∈ shell r) :
    ∃ x ∈ cube (r+1), x 0 = ((r+1:ℕ):ℤ) ∧ test κ r z = test κ r x := by
  have h : ∃ i : Fin 3, radius z = |z i| := by
    unfold radius
    rcases le_total (max |z 1| |z 2|) |z 0| with h₀ | h₀
    · exact ⟨0,max_eq_left h₀⟩
    rw [max_eq_right h₀]
    rcases le_total |z 1| |z 2| with h₁ | h₁
    · exact ⟨2,max_eq_right h₁⟩
    exact ⟨1,max_eq_left h₁⟩
  obtain ⟨i,hi⟩ := h
  obtain ⟨hu,hl⟩ := mem_sdiff.mp hz
  let σ := Equiv.swap 0 i
  let x := reorder σ z
  have hx : x ∈ cube (r+1) := reorder_cube σ hu
  have ha : |x 0| = ((r+1:ℕ):ℤ) := by
    change |z (Equiv.swap 0 i 0)| = _
    rw [Equiv.swap_apply_left,←hi]
    rw [cube_mem] at hu hl
    omega
  by_cases hp : 0 ≤ x 0
  · exact ⟨x,hx,(abs_of_nonneg hp).symm.trans ha,reorder_test σ z⟩
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  refine ⟨reorder τ (mir (reorder τ x)),reorder_cube τ (mirror_cube (reorder_cube τ hx)),?_,
    (reorder_test σ z).trans ((reorder_test τ x).trans
      ((mirror_test _).trans (reorder_test τ _)))⟩
  change reflect (reorder τ x) (τ 0) = _
  rw [show τ 0 = 1 from Equiv.swap_apply_left _ _]
  change (if (1:Fin 3) = 0 then x (τ 1) else -x (τ 1)) = _
  rw [ite_eq_right (by decide),show τ 1 = 0 from Equiv.swap_apply_right _ _]
  exact (abs_of_neg (not_le.mp hp)).symm.trans ha

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.forward_mark
