import SlabPiece

/-! Slab estimates for the physical cubic lattice. -/
noncomputable section
namespace FieldParity.Local.Slabs
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h : ℝ}

theorem through (hk : 0 ≤ κ) (hh : 0 ≤ h) (D M : Finset Cubic) (u : Cubic) (s : ℕ)
    (F : Finset Pattern) (hv : ∀ P ∈ F, Piece M P ∧ Disjoint D P.sites ∧ u ∈ P.sites ∧
      s ≤ P.sites.card) :
    (∑ P ∈ F, atom κ P * tau κ h (D ∪ P.sites)^2) ≤
      tau κ h D^2 * (2 / (1 + cosh (2*h)^s)) := by
  have ht := tendsto_finsetSum (s:=F) (fun P _ =>
    ((tau_tendsto hk hh (D ∪ P.sites)).pow 2).const_mul (atom κ P))
  apply le_of_tendsto_of_tendsto ht (((tau_tendsto hk hh D).pow 2).mul_const _)
  filter_upwards [eventually_ge_atTop (F.biUnion Pattern.sites),
    eventually_ge_atTop ({u} : Finset Cubic)] with Λ hL hu
  have hl (P) (hP : P ∈ F) : P.sites ⊆ Λ :=
    fun _ he => hL (mem_biUnion.mpr ⟨P,hP,he⟩)
  let g := fun P : Pattern => P.readAt Λ
  let G := boxNet h (cubicK κ) Λ
  let d := D.subtype (· ∈ Λ)
  let m := M.subtype (· ∈ Λ)
  let a : Λ := ⟨u,hu (mem_singleton_self _)⟩
  have hK (e) : 0 ≤ G.K e := cubic_pos hk _ _
  have hi : Set.InjOn g (F:Set Pattern) := fun P hP Q hQ he =>
    P.faithful (hl _ hP) (hl _ hQ) he
  refine le_trans ?_ (ConeMass.through G hK hh (fun _ => le_rfl) d m a s)
  let w : ConeMass.Mark Λ (Λ × Λ) → ℝ := fun x =>
    internal x.1.card (ConeMass.raw G x) * ConeMass.tau G (d ∪ x.1)^2
  have hw : (∑ P ∈ F, atom κ P * tauAt κ h (D ∪ P.sites) Λ ^ 2) = ∑ x ∈ F.image g, w x := by
    rw [sum_image hi]
    apply sum_congr rfl
    intro P hP
    have he : (D ∪ P.sites).subtype (· ∈ Λ) = d ∪ (g P).1 := by
      ext v
      simp [d,g,Pattern.readAt]
    rw [tauAt,he,←lift_atom κ h (hl P hP)]
  rw [hw]
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hx
    obtain ⟨hp,hd,h₁,h₂⟩ := hv P hP
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨read (κ:=κ) (h:=h) hp (hl _ hP),
      disjoint_left.mpr (fun _ h₁ h₂ =>
        disjoint_left.mp hd (mem_subtype.mp h₁) (mem_subtype.mp h₂)),
      mem_subtype.mpr h₁,h₂.trans_eq (lift_size (hl _ hP)).symm⟩
  intro x _ _
  have hz := ConeMass.raw_nonneg G hK x
  unfold w internal
  positivity

end FieldParity.Local.Slabs
#print axioms FieldParity.Local.Slabs.through
