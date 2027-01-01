import ParityCount
noncomputable section
namespace FieldParity.Local
open IsingCover IsingCover.Graph Finset Real
open scoped Classical
variable {V E : Type*} (G : Graph V E) (a : Config V E)

/-- Install only positive even ghost occupancies. -/
def fill (T : Finset V) : Config V E :=
  Sum.elim (fun v => if v ∈ T then some false else a (.inl v)) (fun e => a (.inr e))

@[simp] theorem rep_fill (T : Finset V) : rep G (fill a T) = rep G a := rfl

variable [Fintype V] [DecidableEq V]
def block (x : V) : Finset V := univ.filter fun v => rep G a v = rep G a x
@[simp] theorem mem_block (x v : V) : v ∈ block G a x ↔ rep G a v = rep G a x := by
  simp [block]
@[simp] theorem block_fill (T : Finset V) (x : V) :
    block G (fill a T) x = block G a x := rfl

theorem recover (x : V) (hx : Free G a (rep G a x)) (T : Finset V)
    (hT : T ⊆ block G a x) :
    (block G (fill a T) x).filter (fun v => fill a T (.inl v) ≠ none) = T ∧
    Sum.elim (fun v => if v ∈ block G (fill a T) x then none else fill a T (.inl v))
      (fun e => fill a T (.inr e)) = a := by
  constructor
  · ext v
    rw [mem_filter,block_fill]
    by_cases ht : v ∈ T
    · simp [fill,ht, hT ht]
    · by_cases hv : v ∈ block G a x
      · simp [fill,ht,hx v ((mem_block _ _ _ _).mp hv)]
      · simp only [hv,ht,false_and]
  · funext i
    cases i with
    | inl v =>
      by_cases hv : v ∈ block G a x
      · simp only [Sum.elim_inl,block_fill, hv,↓reduceIte,hx v ((mem_block _ _ _ _).mp hv)]
      · rw [Sum.elim_inl,block_fill,ite_eq_right hv]; simp [fill,mt (@hT v) hv]
    | inr e => rfl

variable [Fintype E]

theorem boundary_fill (v : V) (hx : Free G a (rep G a v)) (T : Finset V)
    (hT : T ⊆ block G a v) (x : Spin V) :
    boundary G (fill a T) x = boundary G a x := by
  apply prod_congr rfl
  rintro (v|e) _
  · by_cases ht : v ∈ T
    · simp [fill,ht,hx _ ((mem_block _ _ _ _).mp (hT ht)),phase]
    · simp [fill,ht]
  · rfl

theorem coeff_fill (x : V) (hx : Free G a (rep G a x)) (T : Finset V)
    (hT : T ⊆ block G a x) :
    coeff G (fill a T) = coeff G a * ∏ v ∈ T, (cosh (2 * G.h v) - 1) := by
  unfold coeff
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,mul_right_comm]
  congr 1
  have ht : ∏ v ∈ T, (cosh (2 * G.h v) - 1) =
      ∏ v, if v ∈ T then (cosh (2 * G.h v) - 1) else 1 := by
    rw [← prod_filter, filter_mem_eq_inter,univ_inter]
  rw [ht,← prod_mul_distrib]
  apply prod_congr rfl
  intro v _
  by_cases hv : v ∈ T
  · simp [fill,hv,hx _ ((mem_block _ _ _ _).mp (hT hv)),J,c]
  · simp [fill,hv]

omit [Fintype E] in
theorem lose_one (x : V) (hx : Free G a (rep G a x)) (T : Finset V)
    (hT : T ⊆ block G a x) (ht : T.Nonempty) :
    Fintype.card {r // Roots G (fill a T) r} + 1 = Fintype.card {r // Roots G a r} := by
  rw [Fintype.card_subtype,Fintype.card_subtype]
  have hf : univ.filter (Roots G (fill a T)) =
      (univ.filter (Roots G a)).erase (rep G a x) := by
    ext r
    simp only [mem_filter,mem_univ,true_and,mem_erase,Roots,rep_fill]
    constructor
    · rintro ⟨hr,h⟩
      have hn : r ≠ rep G a x := by
        rintro rfl
        obtain ⟨u,hu⟩ := ht
        simpa [fill,hu] using h u ((mem_block _ _ _ _).mp (hT hu))
      refine ⟨hn,hr,?_⟩
      intro v hv
      have hv' : v ∉ T := fun hc => hn (hv.symm.trans ((mem_block _ _ _ _).mp (hT hc)))
      simpa [fill,hv'] using h v hv
    · rintro ⟨hn,hr,h⟩
      refine ⟨hr,?_⟩
      intro v hv
      have hv' : v ∉ T := fun hc => hn (hv.symm.trans ((mem_block _ _ _ _).mp (hT hc)))
      simp [fill,hv', h v hv]
  rw [hf]
  exact card_erase_add_one (mem_filter.mpr ⟨mem_univ _,rep_rep G a x,hx⟩)

theorem mass_fill (x : V) (hx : Free G a (rep G a x)) (T : Finset V)
    (hT : T ⊆ block G a x) (ht : T.Nonempty) :
    2 * mass G (fill a T) = mass G a * ∏ v ∈ T, (cosh (2 * G.h v) - 1) := by
  unfold mass
  rw [count_labels,count_labels,← lose_one G a x hx T hT ht,pow_succ,coeff_fill G a x hx T hT]
  ring

/-- The exact sum over all even ghost fillings of the selected free component. -/
theorem fiber (x : V) (hx : Free G a (rep G a x)) :
    2 * ∑ T ∈ (block G a x).powerset, mass G (fill a T) =
      mass G a * (1 + ∏ v ∈ block G a x, cosh (2 * G.h v)) := by
  have hf : fill a ∅ = a := by funext i; cases i <;> simp [fill]
  have he : (∏ v ∈ block G a x, cosh (2 * G.h v)) =
      ∑ T ∈ (block G a x).powerset, ∏ v ∈ T, (cosh (2 * G.h v) - 1) := by
    rw [← prod_one_add]
    simp
  rw [he,mul_add,mul_one,mul_sum,mul_sum]
  conv_rhs =>
    lhs
    rw [show mass G a = ∑ T ∈ (block G a x).powerset,
        if T = ∅ then mass G a else 0 by simp]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro T hT
  rcases eq_empty_or_nonempty T with rfl|ht
  · simp [hf,two_mul]
  · simp [ht.ne_empty,mass_fill G a x hx T (mem_powerset.mp hT) ht]

end FieldParity.Local
#print axioms FieldParity.Local.recover
#print axioms FieldParity.Local.lose_one
#print axioms FieldParity.Local.mass_fill
#print axioms FieldParity.Local.fiber
