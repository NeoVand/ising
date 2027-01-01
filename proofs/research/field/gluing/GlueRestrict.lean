import LocalPattern

/-! Extend a finite two-source current by absent states and restrict
its occupied paths to the marked sites. No positivity or nonzero-weight
condition is needed for either direction of the correspondence. -/
noncomputable section
namespace FieldParity.Local
open IsingCover Finset IsingWind.Flat
open scoped Classical
variable {κ h : ℝ} {Λ : Finset Cubic} {x y : Cubic}

namespace Pattern
variable (P : Pattern)

/-- Retraction onto the marked sites, used only for path transport.
Any fixed marked vertex serves as the image of outside vertices. -/
def retract (u : P.sites) (v : Λ) : P.sites :=
  if h : v.val ∈ P.sites then ⟨v.val,h⟩ else u

theorem retract_fixed (u : P.sites) (v : Λ) (hv : v.val ∈ P.sites) :
    P.retract u v = ⟨v.val,hv⟩ := by simp [retract,hv]

theorem restrict_path (u : P.sites) {a b : Λ}
    (p : ConeMass.Path (boxNet h (cubicK κ) Λ) (ConeMass.occupied (P.readAt Λ).2) a b) :
    ConeMass.Path (boxNet 0 (cubicK 0) P.sites) (ConeMass.occupied (P.readAt P.sites).2)
      (P.retract u a) (P.retract u b) := by
  induction p with
  | refl => exact .refl _
  | step i hi =>
    obtain ⟨ha,hb⟩ := P.confined (valPair Λ i) hi
    change ConeMass.Path _ _ (P.retract u i.1) (P.retract u i.2)
    rw [P.retract_fixed u i.1 ha,P.retract_fixed u i.2 hb]
    exact .step ((⟨_,ha⟩,⟨_,hb⟩) : P.sites × P.sites) hi
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b

theorem legal_of_read (hL : P.sites ⊆ Λ) (hx : x ∈ Λ) (hy : y ∈ Λ) (hne : x ≠ y)
    (hv : ConeMass.Valid (boxNet h (cubicK κ) Λ) {⟨x,hx⟩,⟨y,hy⟩} (P.readAt Λ)) :
    P.legal x y := by
  have h₁ : x ∈ P.sites :=
    mem_subtype.mp (hv.marks (mem_insert_self _ _))
  have h₂ : y ∈ P.sites :=
    mem_subtype.mp (hv.marks (mem_insert_of_mem (mem_singleton_self _)))
  refine ⟨h₁,h₂,?_,?_⟩
  · intro v w
    have hv' : inc hL v ∈ (P.readAt Λ).1 := mem_subtype.mpr v.property
    have hw' : inc hL w ∈ (P.readAt Λ).1 := mem_subtype.mpr w.property
    have ht := P.restrict_path ⟨x,h₁⟩ (hv.connected _ hv' _ hw')
    rw [P.retract_fixed _ (inc hL v) v.property,P.retract_fixed _ (inc hL w) w.property] at ht
    exact ht
  · intro s
    have ht := P.inside hL (fun i a => phase a (xor (s i.1) (s i.2))) (by intro; rfl)
    have hn : (⟨x,hx⟩ : Λ) ≠ ⟨y,hy⟩ := fun he => hne (congrArg Subtype.val he)
    apply ht.symm.trans
    apply (hv.source (fun v => s v.val)).trans
    rw [source,prod_insert (by simpa using hn),prod_singleton]

end Pattern

theorem realizePattern (hx : x ∈ Λ) (hy : y ∈ Λ) (hne : x ≠ y)
    {z : ConeMass.Mark Λ (Λ × Λ)}
    (hv : ConeMass.Valid (boxNet h (cubicK κ) Λ) {⟨x,hx⟩,⟨y,hy⟩} z) :
    ∃ P : Pattern, P.legal x y ∧ P.sites = z.1.image Subtype.val ∧ P.readAt Λ = z := by
  let a : Cubic × Cubic → State := fun i =>
    if hi : i.1 ∈ Λ ∧ i.2 ∈ Λ then z.2 (⟨_,hi.1⟩,⟨_,hi.2⟩) else none
  have hc : ∀ i, a i ≠ none → i.1 ∈ z.1.image Subtype.val ∧ i.2 ∈ z.1.image Subtype.val := by
    intro i hi
    unfold a at hi
    split at hi
    · rename_i hin
      obtain ⟨hu,hv⟩ := hv.contained (⟨_,hin.1⟩,⟨_,hin.2⟩) hi
      exact ⟨mem_image_of_mem _ hu,mem_image_of_mem _ hv⟩
    · exact False.elim (hi rfl)
  let P : Pattern := ⟨z.1.image Subtype.val,a,hc⟩
  have hL : P.sites ⊆ Λ := by
    intro v hv
    obtain ⟨u,_,rfl⟩ := mem_image.mp hv
    exact u.property
  have hr : P.readAt Λ = z := by
    apply Prod.ext
    · ext v
      change v ∈ (z.1.image Subtype.val).subtype (· ∈ Λ) ↔ v ∈ z.1
      rw [mem_subtype]
      constructor
      · intro h
        obtain ⟨u,hu,he⟩ := mem_image.mp h
        exact (show u = v from Subtype.ext he) ▸ hu
      · exact mem_image_of_mem _
    · funext i
      change a (valPair Λ i) = z.2 i
      simp [a,valPair]
  exact ⟨P,P.legal_of_read hL hx hy hne (hr.symm ▸ hv),rfl,hr⟩

end FieldParity.Local
#print axioms FieldParity.Local.Pattern.retract_fixed
#print axioms FieldParity.Local.Pattern.restrict_path
#print axioms FieldParity.Local.Pattern.legal_of_read
#print axioms FieldParity.Local.realizePattern

