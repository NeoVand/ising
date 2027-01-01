import LocalTail
noncomputable section
namespace FieldParity.Local
open IsingCover IsingCover.Graph Finset Real
open scoped Classical
variable {V E : Type*} (G : Graph V E) (a : Config V E)
variable [Fintype V] [Fintype E] [DecidableEq V]

theorem witness_block {A B : Finset V} (ha : Parity G a (signs A B))
    (hw : Witness G a B) :
    ∃ x ∈ B, Free G a (rep G a x) ∧ ∃ y ∈ A, y ∈ block G a x := by
  obtain ⟨t,ht,h⟩ := hw
  by_contra! hn
  let u := fun v => t v && decide (∀ y ∈ A, rep G a y ≠ rep G a v)
  have hu : Valid G a u := by
    rintro (v|e) he
    · have he' : t v = false := ht (.inl v) he
      change u v = false
      simp [u,he']
    · have he' : t (G.src e) = t (G.dst e) := ht (.inr e) he
      change u (G.src e) = u (G.dst e)
      simp only [u,he',edge_rep G a he]
  have he := ha u
  have hA : source A u = 1 := by
    apply prod_eq_one
    intro v hv
    have hm : ¬ (∀ y ∈ A, rep G a y ≠ rep G a v) := fun hc => hc v hv rfl
    simp [u,hm,ε]
  have hB : source B u = source B t := by
    apply prod_congr rfl
    intro v hv
    cases he' : t v with
    | false => simp [u,he']
    | true =>
      have hf := free_label G a ht (r:=rep G a v) ((constant_label G a ht v).trans he')
      have hm : ∀ y ∈ A, rep G a y ≠ rep G a v := by
        intro y hy
        exact fun hc => hn v hv hf y hy ((mem_block _ _ _ _).mpr hc)
      simp only [u,decide_eq_true hm,he',Bool.and_true]
  exact h (by simpa only [valid_even G a hu,signs,hA,hB,one_mul] using he)

def Height (p : V → ℤ) := ∀ e, G.K e ≠ 0 →
  p (G.src e) ≤ p (G.dst e) + 1 ∧ p (G.dst e) ≤ p (G.src e) + 1

theorem live (ha : mass G a ≠ 0) {e : E} (he : occupied a e = true) : G.K e ≠ 0 := by
  intro hz
  apply ha
  have hn : a (.inr e) ≠ none := by simpa [occupied] using he
  have hc : coeff G a = 0 := by
    apply prod_eq_zero (mem_univ (.inr e))
    rcases h : a (.inr e) with _|(_|_)
    · contradiction
    · simp [J,hz,c]
    · simp [J,hz,c]
  simp [mass,hc]

theorem crosses (ha : mass G a ≠ 0) {p : V → ℤ} (hp : Height G p)
    {x y : V} {b : Bool} (w : G.Walk (untwisted E) (occupied a) x y b)
    (i : ℤ) (hi : p x ≤ i ∧ i ≤ p y ∨ p y ≤ i ∧ i ≤ p x) :
    ∃ v, rep G a v = rep G a x ∧ p v = i := by
  induction w with
  | nil u => exact ⟨u,rfl,by omega⟩
  | edge e he =>
    have := hp e (live G a ha he)
    by_cases h : p (G.src e) = i
    · exact ⟨_,rfl,h⟩
    · exact ⟨G.dst e,(edge_rep G a (by simpa [occupied] using he)).symm,by omega⟩
  | rev w ih =>
    obtain ⟨v,hv,he⟩ := ih hi.symm
    exact ⟨v,hv.trans w.same_root,he⟩
  | @join u v z _ _ w _ ih ik =>
    by_cases h : p u ≤ i ∧ i ≤ p v ∨ p v ≤ i ∧ i ≤ p u
    · exact ih h
    obtain ⟨j,hj,he⟩ := ik (by omega)
    exact ⟨j,hj.trans w.same_root.symm,he⟩

theorem distance (ha : mass G a ≠ 0) {p : V → ℤ} (hp : Height G p)
    {x y : V} (hy : y ∈ block G a x) {d : ℕ} (hd : p x + d ≤ p y) :
    d + 1 ≤ (block G a x).card := by
  obtain ⟨b,w⟩ := (rep_eq G a x y).mp ((mem_block _ _ _ _).mp hy).symm
  have hs : Icc (p x) (p x + d) ⊆ (block G a x).image p := by
    intro i hi
    obtain ⟨hl,hr⟩ := mem_Icc.mp hi
    obtain ⟨v,hv,he⟩ := crosses G a ha hp w i (Or.inl ⟨hl,hr.trans hd⟩)
    exact mem_image.mpr ⟨v,(mem_block _ _ _ _).mpr hv,he⟩
  have := (card_le_card hs).trans card_image_le
  rw [Int.card_Icc] at this
  omega
end FieldParity.Local
#print axioms FieldParity.Local.witness_block
#print axioms FieldParity.Local.live
#print axioms FieldParity.Local.crosses
#print axioms FieldParity.Local.distance
