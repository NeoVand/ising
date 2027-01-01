import ConeExterior

/-! The color count after gluing follows from an explicit permutation:
one free color for the connected insertion and arbitrary colors on all
sites decoupled in the exterior. -/
noncomputable section
open Finset IsingCover FieldParity
open scoped Classical
namespace ConeMass
variable {V E : Type} {G : Graph V E}
  {x : Mark V E} {y : Config V E} {M D : Finset V} {u : V}

def paint (D : Finset V) (t : Spin V) (f : D → Bool) : Spin V :=
  fun v => if h : v ∈ D then f ⟨v,h⟩ else t v

theorem valid_paint (hy : off G D y) {t : Spin V} (f : D → Bool) :
    FieldParity.Valid G y (paint D t f) ↔ FieldParity.Valid G y t := by
  have he (s : Spin V) (i) (hi : y i ≠ none) :
      left G (paint D s f) i = left G s i ∧ right G (paint D s f) i = right G s i := by
    rcases i with v|e
    · have hv : v ∉ D := fun h => hi (hy.1 v h)
      simp [left,right,paint,hv]
    have hu : G.src e ∉ D := fun h => hi (hy.2 e (by simp [masked,h]))
    have hv : G.dst e ∉ D := fun h => hi (hy.2 e (by simp [masked,h]))
    simp [left,right,paint,hu,hv]
  constructor
  · intro h i hi
    rw [←(he t i hi).1,←(he t i hi).2]
    exact h _ hi
  intro h i hi
  rw [(he t i hi).1,(he t i hi).2]
  exact h _ hi

variable [Fintype E]

theorem valid_plug (hx : Valid G M x) (hy : off G x.1 y) (hu : u ∈ x.1) (t : Spin V) :
    FieldParity.Valid G (plug G x y) t ↔
      FieldParity.Valid G y t ∧ ∀ v ∈ x.1, t v = t u := by
  constructor
  · intro h
    constructor
    · rintro (v|e) he
      · exact h (.inl v) he
      have hm : ¬ masked G x.1 e := fun h => he (hy.2 _ h)
      exact h (.inr e) (by simpa [plug,hm,occupied] using he)
    intro v hv
    have he (e) (he : occupied x.2 e) : t (G.src e) = t (G.dst e) := by
      have hm : masked G x.1 e := by simp [masked,(hx.contained _ he).1]
      exact h (.inr e) (by simpa [plug,hm,occupied] using he)
    exact ((hx.connected v hv u hu).iff (fun w => t w = t u)
      (fun e h => by rw [he _ h])).mpr rfl
  rintro ⟨h,ht⟩ (v|e) he
  · exact h (.inl v) he
  by_cases hm : masked G x.1 e
  · have hn : occupied x.2 e := by simpa [plug,hm,occupied] using he
    obtain ⟨hv,hw⟩ := hx.contained _ hn
    exact (ht _ hv).trans (ht _ hw).symm
  exact h (.inr e) (by simpa [plug,hm,occupied] using he)

def swapLabel (hx : Valid G M x) (hy : off G x.1 y) (hu : u ∈ x.1) :
    ({t // FieldParity.Valid G (plug G x y) t} × (x.1 → Bool)) ≃
    ({t // FieldParity.Valid G y t} × Bool) where
  toFun p := (⟨paint x.1 p.1.val p.2,(valid_paint hy _).mpr
    ((valid_plug hx hy hu _).mp p.1.property).1⟩,p.1.val u)
  invFun p := (⟨paint x.1 p.1.val (fun _ => p.2),(valid_plug hx hy hu _).mpr
    ⟨(valid_paint hy _).mpr p.1.property,fun v hv => by simp [paint,hv,hu]⟩⟩,
    fun v => p.1.val v)
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      funext v
      by_cases hv : v ∈ x.1
      · simpa [paint,hv] using (((valid_plug hx hy hu _).mp p.1.property).2 v hv).symm
      simp [paint,hv]
    funext v
    simp [paint,v.property]
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      funext v
      by_cases hv : v ∈ x.1 <;> simp [paint,hv]
    simp [paint,hu]

variable [Fintype V] [DecidableEq V]

private theorem gate_count (G : Graph V E) (y : Config V E) :
    ∑ t, gate G y t = (Fintype.card {t // FieldParity.Valid G y t}:ℝ) := by
  rw [count_labels, Fintype.card_congr (FieldParity.labelEquiv G y),Fintype.card_fun,
    Fintype.card_bool]
  simp

theorem gate_plug (hx : Valid G M x) (hy : off G x.1 y) (hu : u ∈ x.1) :
    (∑ t, gate G (plug G x y) t) * (2:ℝ)^x.1.card = (∑ t, gate G y t) * 2 := by
  have he := Fintype.card_congr (swapLabel hx hy hu)
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_coe] at he
  rw [gate_count,gate_count]
  exact_mod_cast he

theorem mass_plug (hx : Valid G M x) (hy : off G x.1 y) (hu : u ∈ x.1) :
    FieldParity.mass G (plug G x y) =
      internal x.1.card (raw G x) * FieldParity.mass (cutGraph G x.1) y := by
  unfold FieldParity.mass internal
  rw [coeff_plug hx hy]
  change _ = _ * (coeff _ _ * _ * ∑ t, gate G y t)
  have he := gate_plug hx hy hu
  field_simp
  linear_combination raw G x * coeff (cutGraph G x.1) y * he

theorem plug_sum [DecidableEq E] (hx : Valid G M x) (hu : u ∈ x.1) :
    weight G x = (∑ y : Config V E with off G x.1 y ∧ FieldParity.Empty G y,
      FieldParity.mass G (plug G x y)) / G.Z^2 := by
  have h : weight G x = internal x.1.card (raw G x) *
      (cutGraph G x.1).Z^2 / G.Z^2 := by
    rw [cut_eq,weight,tau,div_pow]
    have hz := G.Z_pos
    field_simp
  rw [h,exterior,mul_sum]
  exact congrArg (·/G.Z^2) (sum_congr rfl fun _ hy =>
    (mass_plug hx (mem_filter.mp hy).2.1 hu).symm)

end ConeMass
#print axioms ConeMass.gate_plug
#print axioms ConeMass.mass_plug
#print axioms ConeMass.plug_sum
