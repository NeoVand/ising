import SlabIsolate
import LocalTau

/-! Slab estimates for the physical cubic lattice. -/
noncomputable section
namespace FieldParity.Local.Slabs
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h : ℝ}

variable {V E : Type} [DecidableEq V] [Fintype E] {G : Graph V E}
  {A B : Finset V} {e : E} {d : ℕ}

def pick (G : Graph V E) (A : Finset V) (e : E) := if G.src e ∈ A then G.src e else G.dst e

theorem picked (he : e ∈ removed G A) : pick G A e ∈ A := by
  obtain ⟨_,_,h⟩ := mem_filter.mp he
  simp only [ConeMass.masked,decide_eq_true_eq] at h
  unfold pick
  split <;> tauto

def Degree (G : Graph V E) (d : ℕ) := ∀ v : V, (removed G {v}).card ≤ d

theorem charge (hd : Degree G d) (A : Finset V) (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) :
    (∑ e ∈ removed G A, f (pick G A e)) ≤ (d:ℝ) * ∑ v ∈ A, f v := by
  rw [←sum_fiberwise_of_maps_to (t:=A) (g:=pick G A)
    (fun _ he => picked he) (fun e => f (pick G A e)),mul_sum]
  apply sum_le_sum
  intro v _
  let S := (removed G A).filter fun e => pick G A e = v
  have hs : S ⊆ removed G {v} := by
    intro e he
    obtain ⟨he,hv⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.1,?_⟩
    simp only [ConeMass.masked,decide_eq_true_eq,mem_singleton]
    unfold pick at hv
    split at hv <;> tauto
  apply le_trans (b:=∑ _ ∈ S, f v)
  · exact le_of_eq (sum_congr rfl fun e he => congrArg f (mem_filter.mp he).2)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hs).trans (hd _))) (hf v)

theorem neighbors (p : V → ℤ) (hp : Height G p) (he : e ∈ removed G A) {u : V}
    (hu : u ∈ foot G e) :
    p (pick G A e) ≤ p u + 1 ∧ p u ≤ p (pick G A e)+1 := by
  have h := hp e (mem_filter.mp he).2.1
  unfold foot at hu
  split at hu
  · simp at hu
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl <;> unfold pick <;> split <;> omega

theorem cube_height (κ h : ℝ) (Λ : Finset Cubic) :
    Height (boxNet h (cubicK κ) Λ) (fun v => v.val 0) := by
  intro e he
  change cubicK κ e.1.val e.2.val ≠ 0 at he
  change e.1.val 0 ≤ e.2.val 0+1 ∧ e.2.val 0 ≤ e.1.val 0+1
  unfold cubicK at he
  split at he
  · rename_i ha
    obtain ⟨i,hi⟩ := ha
    rw [hi,Pi.add_apply,axis]
    split <;> omega
  contradiction

theorem cube_degree (κ h : ℝ) (Λ : Finset Cubic) :
    Degree (boxNet h (cubicK κ) Λ) 6 := by
  intro v
  have hi : Function.Injective (valPair Λ) := fun _ _ eq =>
    Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext (congrArg Prod.snd eq))
  rw [←card_image_of_injective _ hi]
  apply le_trans (b:=(incident {v.val}).card)
  · apply card_le_card
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    obtain ⟨_,hk,ht⟩ := mem_filter.mp hi
    change cubicK κ i.1.val i.2.val ≠ 0 at hk
    apply incident_spec.mpr
    constructor
    · simp only [ConeMass.masked,decide_eq_true_eq,mem_singleton,boxNet,net] at ht
      exact ht.elim (fun h => .inl (mem_singleton.mpr (congrArg Subtype.val h)))
        (fun h => .inr (mem_singleton.mpr (congrArg Subtype.val h)))
    unfold cubicK at hk
    split at hk
    · assumption
    contradiction
  exact card_image_le.trans (by simp)

end FieldParity.Local.Slabs
#print axioms FieldParity.Local.Slabs.charge
#print axioms FieldParity.Local.Slabs.cube_degree
