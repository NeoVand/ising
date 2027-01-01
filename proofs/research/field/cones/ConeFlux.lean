import ConeSlab

/-! Odd incoming and outgoing flux through a distinguished connected
component, with no prescribed route through the slab. -/
noncomputable section
open Finset IsingCover FieldParity
open scoped Classical
namespace ConeMass.Slab
variable {V E : Type} {I : Slab V} {G : Graph V E}
  {a b u v : V} {x : Mark V E} {D U : Finset V}

def below (I : Slab V) (v : V) := I.chart.height v ≤ I.lo
def above (I : Slab V) (v : V) := I.hi < I.chart.height v
def closed (I : Slab V) (G : Graph V E) (x : Mark V E) (D : Finset V) :=
  D ⊆ I.body x ∧ ∀ e, I.link G x e → (G.src e ∈ D ↔ G.dst e ∈ D)

def sign (P : V → Prop) (D : Finset V) (u v : V) (s : State) :=
  if P u ∧ v ∈ D then phase s true else 1
def factor (P : V → Prop) (D : Finset V) (u v : V) (s : State) :=
  sign P D u v s * sign P D v u s

variable [Fintype E]

def flux (G : Graph V E) (x : Mark V E) (P : V → Prop) (D : Finset V) :=
  ∏ e, factor P D (G.src e) (G.dst e) (x.2 e)

theorem split (P : V → Prop) (h : U ⊆ D) :
    flux G x P D = flux G x P U * flux G x P (D \ U) := by
  have hh (u v : V) (s : State) :
      sign P D u v s = sign P U u v s * sign P (D\U) u v s := by
    by_cases hv : v ∈ U
    · simp [sign,hv,h hv]
    simp [sign,hv]
  unfold flux
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  unfold factor
  rw [hh,hh]
  ring

theorem part_closed {M : Finset V} (hx : Valid G M x) (hi : I.within v) :
    I.closed G x (I.part G x v) := by
  refine ⟨sub hi,?_⟩
  intro e he
  obtain ⟨hu,hv⟩ := hx.contained e he.1
  exact ⟨fun h => mem_filter.mpr ⟨hv,(mem_filter.mp h).2.trans (.step e he)⟩,
    fun h => mem_filter.mpr ⟨hu,(mem_filter.mp h).2.trans (Path.step e he).symm⟩⟩

theorem pick {M : Finset V} (hx : Valid G M x) (P : V → Prop)
    (hd : I.closed G x D) (hf : flux G x P D = -1) :
    ∃ v ∈ I.body x, flux G x P (I.part G x v) = -1 := by
  by_contra! hn
  have h (A : Finset V) : I.closed G x A → flux G x P A = 1 := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      intro ha
      rcases A.eq_empty_or_nonempty with rfl|⟨v,hv⟩
      · simp [flux,factor,sign]
      have hm := ha.1 hv
      obtain ⟨hv',hi⟩ := mem_filter.mp hm
      have hs : I.part G x v ⊆ A := by
        intro u hu
        exact ((mem_filter.mp hu).2.iff (fun y => y ∈ A) ha.2).mp hv
      have he := part_closed hx hi
      have hr : I.closed G x (A\I.part G x v) := by
        refine ⟨sdiff_subset.trans ha.1,?_⟩
        intro e h
        simp only [mem_sdiff,ha.2 e h,he.2 e h]
      have ht : A\I.part G x v ⊂ A := by
        refine ⟨sdiff_subset,?_⟩
        exact fun h => (mem_sdiff.mp (h hv)).2 (self hv')
      rw [split P hs,ih _ ht hr,mul_one]
      have hsq : flux G x P (I.part G x v) ^ 2 = 1 := by
        unfold flux
        rw [←prod_pow]
        apply prod_eq_one
        intro e _
        unfold factor sign phase ε
        split_ifs <;> norm_num
      rcases sq_eq_one_iff.mp hsq with h|h
      · exact h
      exact (hn _ hm h).elim
  linarith [h _ hd]

variable [DecidableEq V]
theorem incoming (hb : Box I.chart G) (hx : Valid G {a,b} x)
    (ha : I.below a) (hc : I.above b) (hl : I.lo < I.hi) :
    flux G x I.below (I.body x) = -1 := by
  let s : Spin V := fun v => decide (I.below v)
  have h : flux G x I.below (I.body x) = condition G x.2 s := by
    apply prod_congr rfl
    intro e _
    by_cases he : occupied x.2 e
    · obtain ⟨hu,hv⟩ := hx.contained e he
      have hg := abs_le.mp (hb.height e)
      simp only [factor,sign,edgeBit,s,body,mem_filter,hu,hv,true_and,within,below]
      by_cases h₁ : I.chart.height (G.src e) ≤ I.lo <;>
        by_cases h₂ : I.chart.height (G.dst e) ≤ I.lo
      · simp [h₁,h₂,not_lt.mpr h₁,not_lt.mpr h₂,phase,ε]
      · have hw : I.chart.height (G.dst e) ≤ I.hi := by omega
        simp [h₁,h₂,hw,not_le.mp h₂]
      · have hw : I.chart.height (G.src e) ≤ I.hi := by omega
        simp [h₁,h₂,hw,not_le.mp h₁]
      simp [h₁,h₂,phase,ε]
    have he' := not_not.mp he
    simp [factor,sign,phase,he']
  have he : ¬ I.below b := by unfold above at hc; unfold below; omega
  have hn : a ≠ b := by rintro rfl; contradiction
  rw [h,hx.source]
  simp [source,hn,s,ha,he,ε]

theorem balanced (hx : Valid G {a,b} x) (ha : I.below a) (hc : I.above b)
    (hl : I.lo < I.hi) (hd : I.closed G x D) :
    flux G x I.below D * flux G x I.above D = 1 := by
  let s : Spin V := fun v => decide (v ∈ D)
  have hi (v) (hv : v ∈ D) := (mem_filter.mp (hd.1 hv)).2
  have hn (v) (hv : v ∈ D) : ¬ I.below v ∧ ¬ I.above v :=
    ⟨not_le.mpr (hi v hv).1,not_lt.mpr (hi v hv).2⟩
  have hp (u v) (hs : v ∈ D) (ht : ¬ I.within u) (q : State) :
      sign I.below D u v q * sign I.above D u v q = phase q true := by
    by_cases hu : I.below u
    · have he : ¬ I.above u := by unfold below at hu; unfold above; omega
      simp [sign,hu,he,hs]
    have he : I.above u := by unfold below at hu; unfold above; unfold within at ht; omega
    simp [sign,hu,he,hs]
  have h : flux G x I.below D * flux G x I.above D = condition G x.2 s := by
    unfold flux
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro e _
    by_cases he : occupied x.2 e
    · by_cases hu : G.src e ∈ D <;> by_cases hv : G.dst e ∈ D
      · simp [factor,sign,(hn _ hu).1,(hn _ hu).2,(hn _ hv).1,(hn _ hv).2,
          edgeBit,s,hu,hv,phase,ε]
      · have h₁ : ¬ I.within (G.dst e) := fun h => hv ((hd.2 e ⟨he,hi _ hu,h⟩).mp hu)
        simpa [factor,sign,edgeBit,s,hu,hv] using hp _ _ hu h₁ (x.2 e)
      · have h₂ : ¬ I.within (G.src e) := fun h => hu ((hd.2 e ⟨he,h,hi _ hv⟩).mpr hv)
        simpa [factor,sign,edgeBit,s,hu,hv] using hp _ _ hv h₂ (x.2 e)
      simp [factor,sign,edgeBit,s,hu,hv,phase,ε]
    simp [factor,sign,phase,not_not.mp he]
  have h₁ : a ∉ D := fun h => (hn _ h).1 ha
  have h₂ : b ∉ D := fun h => (hn _ h).2 hc
  rw [h,hx.source]
  simp [source,s,h₁,h₂,ε]

theorem crossing (hb : Box I.chart G) (hx : Valid G {a,b} x)
    (ha : I.below a) (hc : I.above b) (hl : I.lo < I.hi) :
    ∃ v ∈ I.body x, flux G x I.below (I.part G x v) = -1 ∧
      flux G x I.above (I.part G x v) = -1 := by
  have hd : I.closed G x (I.body x) := by
    refine ⟨Subset.rfl,?_⟩
    intro e h
    obtain ⟨hu,hv⟩ := hx.contained e h.1
    simp [body,hu,hv,h.2.1,h.2.2]
  obtain ⟨v,hv,he⟩ := pick hx _ hd (incoming hb hx ha hc hl)
  have hh := balanced hx ha hc hl (part_closed hx (mem_filter.mp hv).2)
  rw [he] at hh
  exact ⟨v,hv,he,by linarith⟩

end ConeMass.Slab
#print axioms ConeMass.Slab.incoming
#print axioms ConeMass.Slab.balanced
#print axioms ConeMass.Slab.crossing
