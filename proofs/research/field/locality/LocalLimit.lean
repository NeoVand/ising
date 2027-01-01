import LocalEmbed
noncomputable section
namespace FieldParity.Local
open IsingCover IsingCover.Graph Finset Real Filter Topology
open scoped Classical
variable {U : Type*} [DecidableEq U] (h : ℝ) (k : U → U → ℝ)

def boxK (Λ : Finset U) (u v : Λ) := k u.val v.val

def boxNet (Λ : Finset U) := net h (boxK k Λ)

def momentAt (A Λ : Finset U) :=
  if A ⊆ Λ then avg (boxNet h k Λ) (A.subtype (· ∈ Λ)) else 0

def bulk (A : Finset U) := ⨆ Λ, momentAt h k A Λ

def inc {Λ Ω : Finset U} (hL : Λ ⊆ Ω) : Λ ↪ Ω where
  toFun x := ⟨x.val,hL x.property⟩
  inj' := fun _ _ he => Subtype.ext (congrArg (fun x : Ω => x.val) he)

theorem inc_sub {A Λ Ω : Finset U} (ha : A ⊆ Λ) (hL : Λ ⊆ Ω) :
    (A.subtype (· ∈ Λ)).map (inc hL) = A.subtype (· ∈ Ω) := by
  ext v
  rw [Finset.mem_map,mem_subtype]
  constructor
  · rintro ⟨u,hu,rfl⟩
    rw [mem_subtype] at hu
    exact hu
  · intro hv
    refine ⟨⟨v.val,ha hv⟩,?_,rfl⟩
    rw [mem_subtype]
    exact hv

theorem local_nonneg (hp : 0 ≤ h) (hk : ∀ u v, 0 ≤ k u v) (A Λ : Finset U) :
    0 ≤ momentAt h k A Λ := by
  unfold momentAt
  split
  · exact gks₁ _ (fun i => hk i.1.val i.2.val) (fun _ => hp) _
  · exact le_rfl

theorem box_mono (hp : 0 ≤ h) (hk : ∀ u v, 0 ≤ k u v) (A : Finset U) :
    Monotone (momentAt h k A) := by
  intro Λ Ω hL
  by_cases ha : A ⊆ Λ
  · have h' : Λ ⊆ Ω := hL
    rw [momentAt,momentAt,ite_eq_left ha,ite_eq_left (ha.trans h'),← inc_sub ha h']
    exact net_mono (inc h') h _ _ hp (fun u v => hk u.val v.val) (fun _ _ => rfl) _
  · rw [momentAt,ite_eq_right ha]
    exact local_nonneg h k hp hk A Ω

theorem box_bdd (A : Finset U) : BddAbove (Set.range (momentAt h k A)) := by
  use 1
  rintro _ ⟨Λ,rfl⟩
  unfold momentAt
  split
  · exact (div_le_one (boxNet h k Λ).Z_pos).mpr ((le_abs_self _).trans (sum_bound _ _))
  · exact zero_le_one

theorem limit (hp : 0 ≤ h) (hk : ∀ u v, 0 ≤ k u v) (A : Finset U) :
    Tendsto (momentAt h k A) atTop (𝓝 (bulk h k A)) :=
  tendsto_atTop_ciSup (box_mono h k hp hk A) (box_bdd h k A)

def pair (x y : U) : Finset U := if x = y then ∅ else {x,y}

def C (x y : U) := bulk h k (pair x y) - bulk h k {x} * bulk h k {y}
def CAt (x y : U) (Λ : Finset U) :=
  momentAt h k (pair x y) Λ - momentAt h k {x} Λ * momentAt h k {y} Λ

theorem limit_C (hp : 0 ≤ h) (hk : ∀ u v, 0 ≤ k u v) (x y : U) :
    Tendsto (CAt h k x y) atTop (𝓝 (C h k x y)) :=
  (limit h k hp hk _).sub ((limit h k hp hk _).mul (limit h k hp hk _))

theorem at_single {Λ : Finset U} {x : U} (hx : x ∈ Λ) :
    momentAt h k {x} Λ = (boxNet h k Λ).mean ⟨x,hx⟩ := by
  have he : ({x} : Finset U).subtype (· ∈ Λ) = {⟨x,hx⟩} := by
    ext u
    simp [Subtype.ext_iff]
  rw [momentAt,ite_eq_left (singleton_subset_iff.mpr hx),he]
  simp [Graph.mean,avg,spinSum,monomial,Graph.moment]

theorem same_box {Λ : Finset U} {x y : U} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    CAt h k x y Λ = (boxNet h k Λ).covariance ⟨x,hx⟩ ⟨y,hy⟩ := by
  let e : Λ × Λ := (⟨x,hx⟩,⟨y,hy⟩)
  have ha : pair x y ⊆ Λ := by
    unfold pair
    split
    · exact empty_subset _
    · exact insert_subset hx (singleton_subset_iff.mpr hy)
  have he : (pair x y).subtype (· ∈ Λ) = foot (boxNet h k Λ) e := by
    ext u
    by_cases hxy : x = y <;> simp [pair,foot,hxy,boxNet,net,e,Subtype.ext_iff]
  rw [CAt,at_single h k hx,at_single h k hy,momentAt,ite_eq_left ha,he]
  unfold avg spinSum Graph.covariance Graph.moment
  simp only [foot_eval]
  rfl
end FieldParity.Local
#print axioms FieldParity.Local.box_mono
#print axioms FieldParity.Local.limit
#print axioms FieldParity.Local.limit_C
#print axioms FieldParity.Local.same_box
