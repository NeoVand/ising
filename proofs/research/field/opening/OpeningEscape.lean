import LocalPattern
import ConeTails

/-! Uniform tightness of the physical two-source component in a free
box. Edges of zero coupling occur in the complete ambient graph, so the
support-to-distance implication is used only on nonzero mass states. -/
noncomputable section
namespace FieldParity.Local
open IsingCover Finset Real IsingWind.Flat
open scoped Classical

theorem marked_escape {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) (hk : ∀ e, 0 ≤ G.K e) {h : ℝ} (hp : 0 ≤ h)
    (hh : ∀ v, h ≤ G.h v) {M : Finset V} {u : V} (hu : u ∈ M)
    {p : V → ℤ} (hs : Height G p) (d : ℕ) (P : ConeMass.Mark V E → Prop)
    (he : ∀ a, P a → ∃ v ∈ a.1, p u + d ≤ p v) :
    ConeMass.Chart.mass G M P ≤ 2 / (1 + cosh (2*h)^(d+1)) := by
  rw [ConeMass.disintegrate G hu]
  apply le_trans _ (size_tail G hk hp hh M ∅ u (d+1))
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [sum_filter,sum_filter]
  apply sum_le_sum
  intro z _
  have hz := mass_nonneg G hk (fun i => hp.trans (hh i)) z
  by_cases hzero : mass G z = 0
  · simp [hzero]
  split
  · rename_i hi
    obtain ⟨⟨hpar,hfree,_⟩,hP⟩ := hi
    obtain ⟨v,hv,hv'⟩ := he _ hP
    have hn : v ∈ block G z u := hv
    have hpin : pinned G M ∅ z := by
      have hx : signs M ∅ = source M := by ext; simp [signs,source]
      exact ⟨hx.symm ▸ hpar,by simp [Pass,base_flux,source]⟩
    rw [ite_eq_left (show rare G M ∅ u (d+1) z from
      ⟨hpin,hfree,distance G z hzero hs hn hv'⟩)]
  · split
    · exact hz
    · exact le_refl _

theorem cube_escape {κ h : ℝ} (hk : 0 ≤ κ) (hp : 0 ≤ h)
    {Λ : Finset Cubic} (hy : (0:Cubic) ∈ Λ) {M : Finset Λ}
    (hu : (⟨0,hy⟩ : Λ) ∈ M) (r : ℕ) :
    ConeMass.Chart.mass (boxNet h (cubicK κ) Λ) M
      (fun z => ¬ z.1.image Subtype.val ⊆ cube r) ≤ 2 / (1 + cosh (2*h)^(r+2)) := by
  have hs : Height (boxNet h (cubicK κ) Λ) (fun i => radius i.val) := by
    intro e he
    change radius e.1.val ≤ radius e.2.val + 1 ∧ radius e.2.val ≤ radius e.1.val + 1
    have := radius_step (κ:=κ) e.1.val e.2.val he
    omega
  apply marked_escape _ (fun i => cubic_pos hk i.1.val i.2.val) hp (fun _ => le_rfl)
    hu hs (r+1)
  intro a ha
  obtain ⟨w,hw,ho⟩ := not_subset.mp ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  refine ⟨v,hv,?_⟩
  rw [cube_mem] at ho
  change radius 0 + ((r+1:ℕ):ℤ) ≤ radius v.val
  rw [show radius 0 = 0 by simp [radius]]
  omega

theorem escape_bound {κ h : ℝ} (hk : 0 ≤ κ) (hp : 0 ≤ h)
    {Λ : Finset Cubic} {x : Cubic} (hx : x ∈ Λ) (hy : (0:Cubic) ∈ Λ) (r : ℕ) :
    ConeMass.Chart.mass (boxNet h (cubicK κ) Λ) {⟨x,hx⟩,⟨0,hy⟩}
      (fun z => ¬ z.1.image Subtype.val ⊆ cube r) ≤ 2 / (1 + cosh (2*h)^(r+1)) := by
  apply (cube_escape hk hp hy (M:={⟨x,hx⟩,⟨0,hy⟩}) (by simp) r).trans
  exact div_le_div_of_nonneg_left (by norm_num) (by have := cosh_pos (2*h); positivity)
    (add_le_add le_rfl (pow_le_pow_right₀ (one_le_cosh _) (by omega)))

end FieldParity.Local
#print axioms FieldParity.Local.marked_escape
#print axioms FieldParity.Local.cube_escape
#print axioms FieldParity.Local.escape_bound
