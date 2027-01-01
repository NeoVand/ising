import GlueMass
import LocalPair

/-! A selected ring is equivalent to a genuine free odd component of
the ambient current, with precisely the specified set of vertices. -/
noncomputable section
namespace FieldGlue.Split
open Finset IsingCover FieldParity
open scoped Classical
variable {V E W A : Type} {G : Graph V E} {N : Net W A}
variable (S : Split G N) (a : Charge A) (b : Config S.U S.B)

@[simp] theorem in_true (w : W) : S.indicator (S.inside w) = true := by
  simp [indicator,paste,inside]

@[simp] theorem out_false (u : S.U) : S.indicator (S.outside u) = false := by
  simp [indicator,paste,outside]

theorem valid_ind : Valid G (S.mix a b) S.indicator := by
  rw [S.valid,indicator,paste_in,paste_out]
  exact ⟨fun _ _ => rfl,by intro i _;cases i <;> rfl⟩

theorem free_in (w : W) : Free G (S.mix a b) (rep G (S.mix a b) (S.inside w)) := by
  intro v hv
  have h := constant_label G (S.mix a b) (S.valid_ind a b) v
  rw [hv,constant_label G _ (S.valid_ind a b),S.in_true] at h
  obtain ⟨i,rfl⟩ := S.vertices.surjective v
  cases i with
  | inl i => exact S.at_in a b i
  | inr i => exact (by have hh := h.trans (S.out_false i);contradiction)

variable [DecidableEq V]

theorem marked (w : W) (hc : connects N a) :
    mark G (S.mix a b) (rep G (S.mix a b) (S.inside w)) = S.indicator := by
  let r := rep G (S.mix a b) (S.inside w)
  have hh := (S.valid a b _).mp (valid_mark G _ (S.free_in a b w))
  have hm i : mark G (S.mix a b) r (S.inside i) = true :=
    (hc _ hh.1 i w).trans (by simp [mark])
  funext v
  obtain ⟨i,rfl⟩ := S.vertices.surjective v
  cases i with
  | inl i => exact (hm i).trans (S.in_true i).symm
  | inr i =>
    have hn : rep G (S.mix a b) (S.outside i) ≠ r := by
      intro he
      have h := constant_label G (S.mix a b) (S.valid_ind a b) (S.outside i)
      rw [he,show r = rep G (S.mix a b) (S.inside w) from rfl,constant_label G _ (S.valid_ind a b),
        S.in_true,S.out_false] at h
      contradiction
    change mark G (S.mix a b) r (S.outside i) = S.indicator (S.outside i)
    simp [mark,hn]

variable {z : Config V E} {r : V}

theorem mixes (h : Free G z r) (hm : mark G z r = S.indicator) :
    ∃ a b, z = S.mix a b := by
  have hi w : rep G z (S.inside w) = r := by
    have hh := congrFun hm (S.inside w)
    simpa [mark] using hh
  have ho u : rep G z (S.outside u) ≠ r := by
    have hh := congrFun hm (S.outside u)
    simpa [mark] using hh
  let p : Charge A := fun e => z (.inr (S.emb e))
  let q : Config S.U S.B := Sum.elim (fun u => z (.inl (S.outside u)))
    (fun e => z (.inr (S.ext e)))
  refine ⟨p,q,?_⟩
  funext j
  rcases j with v|e
  · obtain ⟨i,rfl⟩ := S.vertices.surjective v
    cases i with
    | inl i => exact (h _ (hi i)).trans (S.at_in p q i).symm
    | inr i => exact (S.at_out p q i).symm
  · obtain ⟨i,rfl⟩ := S.edges.surjective e
    rcases i with i|(i|i)
    · exact (S.at_A p q i).symm
    · exact (S.at_B p q i).symm
    · apply Eq.trans _ (S.at_C p q i).symm
      by_contra hn
      have he := edge_rep G z hn
      obtain ⟨w,u,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩ := S.cross i
      · rw [h₁,h₂] at he
        exact ho u (he.symm.trans (hi w))
      · rw [h₁,h₂] at he
        exact ho u (he.trans (hi w))

theorem connects_of_mark (hm : mark G (S.mix a b) r = S.indicator) :
    connects N a := by
  have hi w : rep G (S.mix a b) (S.inside w) = r := by
    simpa [mark] using congrFun hm (S.inside w)
  intro x hx u v
  let y := S.paste x (fun _ => false)
  have hy : Valid G (S.mix a b) y := by
    rw [S.valid]
    unfold y
    rw [paste_in,paste_out]
    exact ⟨hx,by intro i _;cases i <;>rfl⟩
  have he w := constant_label G _ hy (S.inside w)
  have hp w : y (S.inside w) = x w := congrFun (S.paste_in x _) w
  rw [← hp u,← hp v,← he u,← he v,hi,hi]

variable [Fintype V] [Fintype E] [Fintype W] [Fintype A]
theorem occurs_root (w : W) (f : Mask E) (he : FieldParity.Empty G z) :
    S.occurs f z ↔ ∃ r ∈ Local.odd G z f, mark G z r = S.indicator := by
  constructor
  · rintro ⟨a,b,h,rfl⟩
    have hm := S.marked a b w h.2.2
    refine ⟨_,(Local.mem_odd G _ f _).mpr
      ⟨⟨rep_rep G _ _, S.free_in a b w⟩,?_⟩,hm⟩
    rw [hm,S.flux_in]
    exact h.2.1
  · rintro ⟨r,hr,hm⟩
    obtain ⟨⟨_,h⟩,ho⟩ := (Local.mem_odd G _ f _).mp hr
    obtain ⟨a,b,rfl⟩ := S.mixes h hm
    rw [hm,S.flux_in] at ho
    exact ⟨a,b,⟨((S.empty_iff a b).mp he).1,ho,S.connects_of_mark a b hm⟩,rfl⟩

end FieldGlue.Split
#print axioms FieldGlue.Split.in_true
#print axioms FieldGlue.Split.out_false
#print axioms FieldGlue.Split.valid_ind
#print axioms FieldGlue.Split.free_in
#print axioms FieldGlue.Split.marked
#print axioms FieldGlue.Split.mixes
#print axioms FieldGlue.Split.connects_of_mark
#print axioms FieldGlue.Split.occurs_root

