import ConeLabels
import ConeSource

/-! Full finite disintegration into the marked connected component and
its induced exterior. Works with arbitrary source sets and arbitrary
events on all three internal bond states. -/
noncomputable section
open Finset IsingCover FieldParity FieldParity.Local
open scoped Classical
namespace ConeMass
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (G : Graph V E) {M : Finset V} {u v : V}

def recoverMark (u : V) (z : Config V E) := internalMark G (block G z u) z

theorem disintegrate_at (P : Mark V E → Prop)
    (hu : ∀ x, Valid G M x → P x → u ∈ x.1) :
    Chart.mass G M P =
      (∑ z : Config V E with event G M u z ∧ P (recoverMark G u z),
        FieldParity.mass G z) / G.Z^2 := by
  let W := univ.filter (fun x => Valid G M x ∧ P x)
  let Y := fun x : Mark V E => univ.filter (fun y => off G x.1 y ∧ FieldParity.Empty G y)
  let U := W.sigma Y
  have h₁ (p) (hp : p ∈ U) :
      (Valid G M p.1 ∧ P p.1) ∧ (off G p.1.1 p.2 ∧ FieldParity.Empty G p.2) :=
    ⟨(mem_filter.mp (mem_sigma.mp hp).1).2,(mem_filter.mp (mem_sigma.mp hp).2).2⟩
  have h₂ (p) (hp : p ∈ U) : recoverMark G u (plug G p.1 p.2) = p.1 ∧
      externalConfig G (block G (plug G p.1 p.2) u) (plug G p.1 p.2) = p.2 := by
    obtain ⟨⟨hx,hp'⟩,hy,_⟩ := h₁ _ hp
    have h := unglue hx hy (hu _ hx hp')
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  have h₃ : Chart.mass G M P = (∑ p ∈ U, FieldParity.mass G (plug G p.1 p.2)) / G.Z^2 := by
    unfold U
    rw [sum_sigma,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro x hx
    have h := (mem_filter.mp hx).2.1
    rw [←div_eq_mul_inv]
    exact plug_sum h (hu _ h (mem_filter.mp hx).2.2)
  rw [h₃]
  apply congrArg (· / G.Z^2)
  refine sum_bij (fun p _ => plug G p.1 p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨⟨hx,hp'⟩,hy,he⟩ := h₁ _ hp
    exact mem_filter.mpr ⟨mem_univ _,event_plug hx (hu _ hx hp') hy he,
      (h₂ p hp).1.symm ▸ hp'⟩
  · rintro ⟨x,y⟩ hp ⟨a,b⟩ hq he
    have ha := h₂ _ hp
    have hb := h₂ _ hq
    dsimp only at ha hb he
    rw [he] at ha
    have hx := ha.1.symm.trans hb.1
    have hy := ha.2.symm.trans hb.2
    rw [hx,hy]
  intro z hz
  obtain ⟨he,hp⟩ := (mem_filter.mp hz).2
  exact ⟨⟨recoverMark G u z,externalConfig G (block G z u) z⟩,mem_sigma.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,internal_valid he,hp⟩,mem_filter.mpr
      ⟨mem_univ _,external_off he.2.1,external_empty he⟩⟩,rebuild G _ _⟩

theorem disintegrate (hu : u ∈ M) (P : Mark V E → Prop) :
    Chart.mass G M P =
      (∑ z : Config V E with event G M u z ∧ P (recoverMark G u z),
        FieldParity.mass G z) / G.Z^2 := by
  exact disintegrate_at G P (fun _ hx _ => hx.marks hu)

theorem total_eq (hu : u ∈ M) :
    Chart.total G M =
      (∑ z : Config V E with event G M u z, FieldParity.mass G z) / G.Z^2 := by
  simpa [Chart.mass,Chart.total] using disintegrate G hu (fun _ => True)

theorem physical (huv : u ≠ v) :
    Chart.total G {u,v} =
      spinJoint G {u} {v} / G.Z - spinSum G {u} / G.Z * (spinSum G {v} / G.Z) := by
  rw [total_eq G (show v ∈ ({u,v}:Finset V) by simp),spin_pair,sum_filter]
  apply congrArg (· / G.Z^2)
  apply sum_congr rfl
  intro z _
  have he : source ({u,v} : Finset V) = signs {u} {v} := by
    funext s
    simp [source,signs,huv]
  have hm : ({u,v} : Finset V) ⊆ block G z v ↔ rep G z u = rep G z v := by
    simp [insert_subset_iff]
  simp only [event,he,hm]

end ConeMass
#print axioms ConeMass.disintegrate_at
#print axioms ConeMass.disintegrate
#print axioms ConeMass.total_eq
#print axioms ConeMass.physical
