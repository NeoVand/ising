import LocalObservable
import LocalSurface
import ConePhysical
noncomputable section
namespace FieldParity.Local
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open WindingBand SpinOverlap
open scoped Classical

def incident (D : Finset Cubic) :=
  (D ×ˢ (univ : Finset (Fin 3 × Bool))).image fun z =>
    if z.2.2 then (z.1,z.1 + axis z.2.1) else (z.1 - axis z.2.1,z.1)

theorem incident_spec {D : Finset Cubic} {x y : Cubic} :
    (x,y) ∈ incident D ↔ (x ∈ D ∨ y ∈ D) ∧ ∃ j, y = x + axis j := by
  constructor
  · intro hm
    obtain ⟨⟨z,j,b⟩,hz,he⟩ := mem_image.mp hm
    have hu := (mem_product.mp hz).1
    cases b <;> simp at he
    · obtain ⟨rfl,rfl⟩ := he
      exact ⟨Or.inr hu,j,by simp⟩
    · obtain ⟨rfl,rfl⟩ := he
      exact ⟨Or.inl hu,j,rfl⟩
  · rintro ⟨hx,j,rfl⟩
    apply mem_image.mpr
    rcases hx with hx|hy
    · exact ⟨(x,j,true),mem_product.mpr ⟨hx,mem_univ _⟩,rfl⟩
    · exact ⟨(x + axis j,j,false),mem_product.mpr ⟨hy,mem_univ _⟩,by simp⟩

def stencil (D : Finset Cubic) :=
  D ∪ ((incident D).image Prod.fst ∪ (incident D).image Prod.snd)

def vertexInv (h : ℝ) (x : Cubic) (s : Spin Cubic) := field (-h) (s x)
def edgeInv (κ : ℝ) (e : Cubic × Cubic) (s : Spin Cubic) :=
  interaction (-κ) (s e.1) (s e.2)

def modifier (κ h : ℝ) (D : Finset Cubic) (s : Spin Cubic) :=
  (∏ e ∈ incident D, edgeInv κ e s) * ∏ v ∈ D, vertexInv h v s

variable {κ h : ℝ} {D Λ : Finset Cubic}

theorem modifier_obs (hk : 0 ≤ κ) (hp : 0 ≤ h) (D : Finset Cubic) :
    Observable h (cubicK κ) (modifier κ h D) := by
  unfold modifier
  apply prod_observable _ _ (incident D) (edgeInv κ)
  · intro e
    refine ⟨cosh (-κ),sinh (-κ),pair e.1 e.2,?_⟩
    intro s
    have ht : monomial (pair e.1 e.2) s = spin (s e.1) * spin (s e.2) := by
      by_cases he : e.1 = e.2
      · simp [pair,he,monomial]
        cases s e.2 <;> norm_num [spin]
      · simp [pair,he,monomial]
    rw [ht,edgeInv]
    cases s e.1 <;> cases s e.2 <;> simp [interaction,spin,cosh_eq,sinh_eq] <;> ring
  · have hu (i : Cubic) : ∃ c d B, ∀ s, vertexInv h i s = c + d * monomial B s := by
      refine ⟨cosh (-h),sinh (-h),{i},?_⟩
      intro s
      simp only [vertexInv,field,monomial,prod_singleton]
      cases s i <;> simp [spin,cosh_eq,sinh_eq] <;> ring
    simpa using prod_observable h (cubicK κ) D (vertexInv h) hu
      (one_observable h _ hp (cubic_pos hk))


theorem site_cancel (hd : D ⊆ Λ) (s : Spin Λ) :
    (∏ v : Λ, ConeMass.site h (s v) (decide (v ∈ D.subtype (· ∈ Λ)))) =
    (∏ v : Λ, field h (s v)) * ∏ v ∈ D, vertexInv h v (extend Λ s) := by
  have he : (∏ v ∈ D, vertexInv h v (extend Λ s)) =
      ∏ v : Λ, if v ∈ D.subtype (· ∈ Λ) then vertexInv h v.val (extend Λ s) else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,univ_inter]
    exact (restrict_prod hd _).symm
  rw [he,← prod_mul_distrib]
  apply prod_congr rfl
  intro v _
  by_cases hv : v ∈ D.subtype (· ∈ Λ)
  · rw [ite_eq_left hv,decide_eq_true hv]
    simp only [ConeMass.site,↓reduceIte,vertexInv,extend_coe,field,← exp_add]
    ring_nf
    simp
  · rw [ite_eq_right hv,decide_eq_false hv]
    simp [ConeMass.site]

theorem edge_cancel (hd : stencil D ⊆ Λ) (s : Spin Λ) :
    let G := boxNet h (cubicK κ) Λ
    (∏ i, ConeMass.bond (G.K i) (s (G.src i)) (s (G.dst i))
      (ConeMass.masked G (D.subtype (· ∈ Λ)) i)) =
    (∏ i, interaction (G.K i) (s (G.src i)) (s (G.dst i))) *
      ∏ e ∈ incident D, edgeInv κ e (extend Λ s) := by
  intro G
  have he : (∏ e ∈ incident D, edgeInv κ e (extend Λ s)) =
      ∏ i : Λ × Λ, if valPair Λ i ∈ incident D then edgeInv κ (valPair Λ i) (extend Λ s) else 1 := by
    rw [← prod_filter]
    symm
    apply prod_bij (fun i _ => valPair Λ i)
    · exact fun _ hi => (mem_filter.mp hi).2
    · intro i _ j _ hij
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hij)) (Subtype.ext (congrArg Prod.snd hij))
    · intro e hv
      have ha : e.1 ∈ Λ := hd (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ hv)))
      have hb : e.2 ∈ Λ := hd (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hv)))
      exact ⟨(⟨_,ha⟩,⟨_,hb⟩),mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩
    · exact fun _ _ => rfl
  rw [he,← prod_mul_distrib]
  apply prod_congr rfl
  rintro ⟨x,y⟩ _
  simp only [G,boxNet,boxK,net,ConeMass.masked,ConeMass.bond,mem_subtype,
    valPair,incident_spec,edgeInv,extend_coe,cubicK,decide_eq_true_eq]
  by_cases hx : x.val ∈ D ∨ y.val ∈ D
  · by_cases hy : ∃ j, y.val = x.val + axis j
    · simp [hx,hy,interaction,← exp_add]
    · simp [hx,hy,interaction]
  · simp [hx]


def tauAt (κ h : ℝ) (D Λ : Finset Cubic) :=
  ConeMass.tau (boxNet h (cubicK κ) Λ) (D.subtype (· ∈ Λ))

theorem tau_eq (hd : stencil D ⊆ Λ) :
    tauAt κ h D Λ = weighted h (cubicK κ) (modifier κ h D) ∅ Λ := by
  have ha : D ⊆ Λ := (subset_union_left (s₁:=D)).trans hd
  simp only [tauAt,ConeMass.tau,weighted,Graph.moment,monomial,prod_empty,mul_one]
  congr 1
  apply sum_congr rfl
  intro s _
  unfold ConeMass.zcut
  rw [edge_cancel hd]
  have he := site_cancel (h:=h) ha s
  unfold Graph.weight modifier
  simp only [boxNet,net] at he ⊢
  rw [he]
  ring

theorem floor_modifier (hk : 0 ≤ κ) (hp : 0 ≤ h) (D : Finset Cubic) (s : Spin Cubic) :
    exp (-κ)^(incident D).card * exp (-h)^D.card ≤ modifier κ h D s := by
  rw [modifier,← prod_const,← prod_const]
  have ht (e : Cubic × Cubic) (_ : e ∈ incident D) : exp (-κ) ≤ edgeInv κ e s := by
    unfold edgeInv interaction
    apply exp_le_exp.mpr
    cases s e.1 <;> cases s e.2 <;> simp [spin] <;> linarith
  have hu (v : Cubic) (_ : v ∈ D) : exp (-h) ≤ vertexInv h v s := by
    unfold vertexInv field
    apply exp_le_exp.mpr
    cases s v <;> simp [spin]
    linarith
  exact mul_le_mul (prod_le_prod₀ (fun _ _ => (exp_pos _).le) ht)
    (prod_le_prod₀ (fun _ _ => by positivity) hu) (by positivity)
    (prod_nonneg (fun _ _ => by unfold edgeInv interaction; positivity))

/-- The deletion ratio of the cone proof has a strictly positive limit
along the directed family of arbitrary free volumes. -/
theorem tau_limit (hk : 0 ≤ κ) (hp : 0 ≤ h) (D : Finset Cubic) :
    ∃ z > 0, Tendsto (tauAt κ h D) atTop (𝓝 z) := by
  obtain ⟨z,hz⟩ := modifier_obs hk hp D ∅
  refine ⟨z,?_,hz.congr' ?_⟩
  · let L := exp (-κ)^(incident D).card * exp (-h)^D.card
    have hL : 0 < L := by unfold L; positivity
    apply hL.trans_le
    apply ge_of_tendsto hz
    filter_upwards with Ω
    let G := boxNet h (cubicK κ) Ω
    change L ≤ G.moment _ / G.Z
    rw [le_div_iff₀ G.Z_pos,mul_comm,Graph.Z,Graph.moment,sum_mul]
    apply sum_le_sum
    intro s _
    simp only [monomial,prod_empty,mul_one]
    exact mul_le_mul_of_nonneg_left (floor_modifier hk hp D _) (G.weight_pos s).le
  · filter_upwards [eventually_ge_atTop (stencil D)] with Ω hΩ
    exact (tau_eq hΩ).symm

end FieldParity.Local
#print axioms FieldParity.Local.incident_spec
#print axioms FieldParity.Local.modifier_obs
#print axioms FieldParity.Local.tau_eq
#print axioms FieldParity.Local.floor_modifier
#print axioms FieldParity.Local.tau_limit
