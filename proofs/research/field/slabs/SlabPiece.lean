import LocalPattern
import ConeShared

/-! Slab estimates for the physical cubic lattice. -/
noncomputable section
namespace FieldParity.Local.Slabs
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h : ℝ}

def atom (κ : ℝ) (P : Pattern) := internal P.sites.card (P.raw κ)

def Piece (M : Finset Cubic) (P : Pattern) :=
  M ⊆ P.sites ∧
  (∀ v w : P.sites, ConeMass.Path (boxNet 0 (cubicK 0) P.sites)
    (ConeMass.occupied (P.readAt P.sites).2) v w) ∧
  ∀ s : Spin Cubic, (∏ i ∈ P.sites ×ˢ P.sites,
    phase (P.state i) (xor (s i.1) (s i.2))) = source M s

theorem read {P : Pattern} {M Λ : Finset Cubic} (hl : Piece M P) (hL : P.sites ⊆ Λ) :
    ConeMass.Valid (boxNet h (cubicK κ) Λ) (M.subtype (· ∈ Λ)) (P.readAt Λ) := by
  obtain ⟨hm,hc,hs⟩ := hl
  constructor
  · intro i hi
    exact mem_subtype.mpr (hm (mem_subtype.mp hi))
  · intro i hi
    obtain ⟨ha,hb⟩ := P.confined (valPair Λ i) hi
    simp only [Pattern.readAt,mem_subtype]
    exact ⟨ha,hb⟩
  · intro v hv w hw
    have lift (a b : P.sites) (p : ConeMass.Path (boxNet 0 (cubicK 0) P.sites)
        (ConeMass.occupied (P.readAt P.sites).2) a b) :
        ConeMass.Path (boxNet h (cubicK κ) Λ) (ConeMass.occupied (P.readAt Λ).2)
          (inc hL a) (inc hL b) := by
      induction p with
      | refl => exact .refl _
      | step i hi => exact .step (inc hL i.1,inc hL i.2) hi
      | symm _ ih => exact ih.symm
      | trans _ _ a b => exact a.trans b
    exact lift ⟨_,mem_subtype.mp hv⟩ ⟨_,mem_subtype.mp hw⟩ (hc _ _)
  intro s
  have ht := P.inside hL (fun i a =>
    phase a (xor (extend Λ s i.1) (extend Λ s i.2))) (by intro; rfl)
  rw [hs,source,←restrict_prod (hm.trans hL)] at ht
  simp only [valPair,extend_coe] at ht
  exact ht

theorem atom_nonneg (hk : 0 ≤ κ) (P : Pattern) : 0 ≤ atom κ P := by
  have h : 0 ≤ P.raw κ := prod_nonneg (fun i _ => c_nonneg (cubic_pos hk _ _) _)
  unfold atom internal
  positivity

theorem tau_strict (hk : 0 ≤ κ) (hh : 0 ≤ h) (D : Finset Cubic) : 0 < tau κ h D := by
  obtain ⟨v,hv,ht⟩ := tau_limit hk hh D
  rwa [tau,ht.limUnder_eq]

theorem lift_size {P : Pattern} {Λ : Finset Cubic} (hl : P.sites ⊆ Λ) :
    (P.readAt Λ).1.card = P.sites.card := by
  apply card_bij (fun x _ => x.val)
  · intro v hv
    exact mem_subtype.mp hv
  · exact fun _ _ _ _ => Subtype.ext
  exact fun v hv => ⟨⟨v,hl hv⟩,mem_subtype.mpr hv,rfl⟩

theorem lift_atom (κ h : ℝ) {P : Pattern} {Λ : Finset Cubic} (hl : P.sites ⊆ Λ) :
    internal (P.readAt Λ).1.card (ConeMass.raw (boxNet h (cubicK κ) Λ) (P.readAt Λ)) =
      atom κ P := by
  rw [lift_size hl,atom]
  exact congrArg (internal P.sites.card)
    (P.inside hl (fun i s => c (cubicK κ i.1 i.2) s) (by intro; rfl))

end FieldParity.Local.Slabs
#print axioms FieldParity.Local.Slabs.read
#print axioms FieldParity.Local.Slabs.lift_atom
