import GlueCycle

/-! Localize conservation and connectivity by extending test functions
that agree at the two endpoints by a common exterior constant. -/
noncomputable section
namespace FieldGlue
open Finset FieldParity
open scoped Classical
variable {M : ℕ} [NeZero M] {X E : Fin M → Type}
variable {G : Cycle X E} {a : Charge (ArcE E)} {i : Fin M}

omit [NeZero M] in
theorem reaches (x : Piece (X i) → Bool) (hx : x none = x (some none)) :
    ∃ y : ∀ j, Piece (X j) → Bool,
      y i = x ∧ (∀ j, j ≠ i → y j = fun _ => x none) ∧
      (∀ j, y j none = x none ∧ y j (some none) = x none) := by
  let y := Function.update (β := fun j => Piece (X j) → Bool) (fun _ _ => x none) i x
  have h j (hj : j ≠ i) : y j = fun _ => x none := Function.update_of_ne hj _ _
  have he : y i = x := Function.update_self _ _ _
  refine ⟨y,he,h,?_⟩
  intro j
  by_cases hj : j = i
  · subst j
    rw [he]
    exact ⟨rfl,hx.symm⟩
  · rw [h j hj]
    exact ⟨rfl,rfl⟩

theorem restricts (hc : connects (glue G) a) (x : Piece (X i) → Bool)
    (hh : stays (G i) (charges a i) x) (hx : x none = x (some none)) :
    ∀ u v, x u = x v := by
  obtain ⟨y,he,hj,hs⟩ := reaches (i := i) x hx
  have h := aligned y (fun j => (hs j).1.trans (hs _).2.symm)
  have hy : stays (glue G) a (assemble y) := by
    rw [stays_glue]
    intro j
    rw [h]
    by_cases hk : j = i
    · subst j
      rwa [he]
    · rw [hj _ hk]
      exact fun _ _ => rfl
  intro u v
  rw [← he,← h]
  exact hc _ hy _ _

variable [∀ j, Fintype (E j)]

theorem even_local (hc : sourceless (glue G) a) (x : Piece (X i) → Bool)
    (hx : x none = x (some none)) : bd (G i) (charges a i) x = 1 := by
  obtain ⟨y,he,hj,hs⟩ := reaches (i := i) x hx
  have h := hc (assemble y)
  rw [bd_aligned G a y (fun j => (hs j).1.trans (hs _).2.symm),
    prod_eq_single_of_mem i (mem_univ _),he] at h
  · exact h
  · intro j _ hn
    rw [hj _ hn]
    exact bd_constant _ _ _

theorem odd_local (hc : sourceless (glue G) a)
    (ho : bd (G i) (charges a i) (exit _) = -1) :
    pair (G i) (charges a i) (start _) (stop _) := by
  intro x
  by_cases hx : x none = x (some none)
  · rw [even_local hc x hx]
    simp [start,stop,hx,ε]
  · have hh : plus x (exit _) none = plus x (exit _) (some none) := by
      simp only [plus,exit]
      cases h : x none <;> cases h' : x (some none) <;> simp_all
    have he := even_local (i := i) hc _ hh
    rw [bd_plus,ho] at he
    have hn : xor (x (some none)) (x none) = true := by
      cases h : x none <;> cases h' : x (some none) <;> simp_all
    rw [start,stop,hn]
    unfold ε
    norm_num
    linarith

theorem connected_local (hc : connects (glue G) a)
    (hp : pair (G i) (charges a i) (start _) (stop _)) :
    connects (G i) (charges a i) :=
  fun x hx => restricts (i := i) hc x hx (hp.ends hx).symm

end FieldGlue
#print axioms FieldGlue.reaches
#print axioms FieldGlue.restricts
#print axioms FieldGlue.even_local
#print axioms FieldGlue.odd_local
#print axioms FieldGlue.connected_local

