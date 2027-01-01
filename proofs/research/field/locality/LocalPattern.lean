import LocalTau
import ConeRedirect
noncomputable section
namespace FieldParity.Local
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open WindingBand SpinOverlap
open scoped Classical

def tau (κ h : ℝ) (D : Finset Cubic) := limUnder atTop (tauAt κ h D)

theorem tau_tendsto {κ h : ℝ} (hk : 0 ≤ κ) (hp : 0 ≤ h) (D : Finset Cubic) :
    Tendsto (tauAt κ h D) atTop (𝓝 (tau κ h D)) := by
  obtain ⟨z,_,hz⟩ := tau_limit hk hp D
  rwa [tau,hz.limUnder_eq]

structure Pattern where
  sites : Finset Cubic
  state : Cubic × Cubic → State
  confined : ∀ i, state i ≠ none → i.1 ∈ sites ∧ i.2 ∈ sites

namespace Pattern

variable (P : Pattern) {Λ : Finset Cubic}

def readAt (Λ : Finset Cubic) : ConeMass.Mark Λ (Λ × Λ) :=
  (P.sites.subtype (· ∈ Λ), fun i => P.state (valPair Λ i))

def legal (x y : Cubic) :=
  x ∈ P.sites ∧ y ∈ P.sites ∧
  (∀ v w : P.sites, ConeMass.Path (boxNet 0 (cubicK 0) P.sites)
    (ConeMass.occupied (P.readAt P.sites).2) v w) ∧
  ∀ s : Spin Cubic, (∏ i ∈ P.sites ×ˢ P.sites,
    phase (P.state i) (xor (s i.1) (s i.2))) = ε (s x) * ε (s y)

def raw (κ : ℝ) := ∏ i ∈ P.sites ×ˢ P.sites, c (cubicK κ i.1 i.2) (P.state i)
def weight (κ h : ℝ) := internal P.sites.card (P.raw κ) * tau κ h P.sites ^ 2

theorem inside (hL : P.sites ⊆ Λ) (f : Cubic × Cubic → State → ℝ)
    (he : ∀ i, f i none = 1) :
    (∏ i : Λ × Λ, f (valPair Λ i) ((P.readAt Λ).2 i)) =
      ∏ i ∈ P.sites ×ˢ P.sites, f i (P.state i) := by
  apply prod_bij_ne_one (fun i _ _ => valPair Λ i)
  · intro i _ hi
    apply mem_product.mpr
    apply P.confined
    intro h
    exact hi (by change f _ (P.state _) = _; rw [h,he])
  · intro i _ _ j _ _ hij
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hij)) (Subtype.ext (congrArg Prod.snd hij))
  · intro i hi hn
    obtain ⟨ha,hb⟩ := mem_product.mp hi
    exact ⟨(⟨_,hL ha⟩,⟨_,hL hb⟩),mem_univ _,hn,rfl⟩
  · exact fun _ _ _ => rfl

theorem read_weight (κ h : ℝ) (hL : P.sites ⊆ Λ) :
    ConeMass.weight (boxNet h (cubicK κ) Λ) (P.readAt Λ) =
    internal P.sites.card (P.raw κ) * tauAt κ h P.sites Λ ^ 2 := by
  have hm : (P.readAt Λ).1.card = P.sites.card := by
    apply card_bij (fun x _ => x.val)
    · intro v hv
      exact (mem_subtype.mp hv)
    · exact fun _ _ _ _ => Subtype.ext
    · exact fun v hv => ⟨⟨v,hL hv⟩,by simp [readAt,hv],rfl⟩
  have he : ConeMass.raw (boxNet h (cubicK κ) Λ) (P.readAt Λ) = P.raw κ :=
    P.inside hL (fun i s => c (cubicK κ i.1 i.2) s) (by intro; rfl)
  rw [ConeMass.weight,he,hm]
  rfl

theorem read_limit {κ h : ℝ} (hk : 0 ≤ κ) (hp : 0 ≤ h) :
    Tendsto (fun Λ => ConeMass.weight (boxNet h (cubicK κ) Λ) (P.readAt Λ))
      atTop (𝓝 (P.weight κ h)) := by
  apply (((tau_tendsto hk hp P.sites).pow 2).const_mul (internal P.sites.card (P.raw κ))).congr'
  filter_upwards [eventually_ge_atTop P.sites] with Ω hΩ
  exact (P.read_weight _ _ hΩ).symm


theorem faithful {Q : Pattern} (hP : P.sites ⊆ Λ) (hQ : Q.sites ⊆ Λ)
    (he : P.readAt Λ = Q.readAt Λ) : P = Q := by
  have hv (v : Λ) : v.val ∈ P.sites ↔ v.val ∈ Q.sites := by
    have := congrArg Prod.fst he
    simpa only [readAt,mem_subtype] using
      (show v ∈ (P.readAt Λ).1 ↔ v ∈ (Q.readAt Λ).1 by rw [this])
  have ha : P.sites = Q.sites := by
    ext v
    exact ⟨fun h => (hv ⟨v,hP h⟩).mp h,fun h => (hv ⟨v,hQ h⟩).mpr h⟩
  have hb : P.state = Q.state := by
    funext i
    by_cases hi : i.1 ∈ Λ ∧ i.2 ∈ Λ
    · exact congrFun (congrArg Prod.snd he) (⟨_,hi.1⟩,⟨_,hi.2⟩)
    have hz (R : Pattern) (hr : R.sites ⊆ Λ) : R.state i = none := by
      by_contra hn
      exact hi ⟨hr (R.confined _ hn).1,hr (R.confined _ hn).2⟩
    rw [hz P hP,hz Q hQ]
  cases P; cases Q; congr

theorem read_valid {κ h : ℝ} {x y : Cubic} (hl : P.legal x y)
    (hL : P.sites ⊆ Λ) (hx : x ∈ Λ) (hy : y ∈ Λ) (hne : x ≠ y) :
    ConeMass.Valid (boxNet h (cubicK κ) Λ) {⟨x,hx⟩,⟨y,hy⟩} (P.readAt Λ) := by
  obtain ⟨hu,hv,hc,hs⟩ := hl
  constructor
  · simp [readAt,insert_subset_iff,hu,hv]
  · intro i hi
    obtain ⟨ha,hb⟩ := P.confined (valPair Λ i) hi
    simp only [readAt,mem_subtype]
    exact ⟨ha,hb⟩
  · intro v hv' w hw
    have lift (a b : P.sites) (p : ConeMass.Path (boxNet 0 (cubicK 0) P.sites)
        (ConeMass.occupied (P.readAt P.sites).2) a b) :
        ConeMass.Path (boxNet h (cubicK κ) Λ) (ConeMass.occupied (P.readAt Λ).2)
          (inc hL a) (inc hL b) := by
      induction p with
      | refl => exact .refl _
      | step i hi => exact .step (inc hL i.1,inc hL i.2) hi
      | symm _ ih => exact ih.symm
      | trans _ _ a b => exact a.trans b
    simp only [readAt,mem_subtype] at hv' hw
    exact lift ⟨_,hv'⟩ ⟨_,hw⟩ (hc _ _)
  · intro s
    have ht := P.inside hL (fun i a =>
      phase a (xor (extend Λ s i.1) (extend Λ s i.2))) (by intro; rfl)
    rw [hs] at ht
    have hn : (⟨x,hx⟩ : Λ) ≠ ⟨y,hy⟩ := fun he => hne (congrArg Subtype.val he)
    simp only [valPair,extend_coe] at ht
    rw [source,prod_insert (by simpa using hn),prod_singleton]
    simp only [extend,dite_eq_left hx,dite_eq_left hy] at ht
    exact ht

end Pattern
end FieldParity.Local
#print axioms FieldParity.Local.tau_tendsto
#print axioms FieldParity.Local.Pattern.read_weight
#print axioms FieldParity.Local.Pattern.read_limit
#print axioms FieldParity.Local.Pattern.faithful
#print axioms FieldParity.Local.Pattern.read_valid
