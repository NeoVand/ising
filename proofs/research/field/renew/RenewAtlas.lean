import RenewProfile

/-! Atlas of all linear words at height t and offset u.  The index set
is just the possible lengths. No completeness certificate is assumed. -/
noncomputable section
open Finset Real IsingBand WindingBand IsingCyclic Filter Topology
open scoped Classical
namespace FieldParity.Local.Renew
variable {p : Pole.Law} {a c m κ h : ℝ}
variable {A : Type} {B : ℕ} (E : Alphabet A B)
namespace Alphabet
variable {t : ℕ} {u : Offset}

abbrev Span (t : ℕ) := ↥(Icc 1 t)

def batch (t : ℕ) (u : Offset) (i : Span t) : Batch t where
  M := i.val
  nz := ⟨Nat.ne_of_gt (mem_Icc.mp i.property).1⟩
  size := (mem_Icc.mp i.property).2
  X := E.Raw i.val t u
  fin := inferInstance
  P := E.profile i.val t u
  valid := E.profile_valid _ _ _

def letter (z : Diagram (E.batch t u)) (i : Fin (E.batch t u z.1).M) :=
  (E.atPos (M:=z.1.val) (t:=t) (u:=u) z.2.1 i, (z.2.2 i).val)

theorem plain (z : Diagram (E.batch t u)) :
    (List.ofFn (E.letter z)).map Prod.fst = (show E.Raw z.1.val t u from z.2.1).val := by
  rw [List.map_ofFn]
  exact E.listed (M:=z.1.val) (t:=t) (u:=u) z.2.1

theorem letter_unique (z z' : Diagram (E.batch t u))
    (he : List.ofFn (E.letter z) = List.ofFn (E.letter z')) : z = z' := by
  rcases z with ⟨i,y,s⟩
  rcases z' with ⟨j,w,r⟩
  have hij : i = j := by
    apply Subtype.ext
    have h := congrArg List.length he
    rw [List.length_ofFn,List.length_ofFn] at h
    exact h
  subst j
  have hw := congrArg (List.map Prod.fst) he
  rw [E.plain,E.plain] at hw
  have hy : y = w := Subtype.ext hw
  subst w
  have hsr : s = r := by
    funext k
    apply Fin.ext
    exact congrArg Prod.snd (congrFun (List.ofFn_injective he) k)
  rw [hsr]

theorem letter_all (ht : 0 < t) (w : List (A × ℕ)) (hw : Fits Prod.snd w)
    (he : (w.map E.ht).sum = t) (hu : (w.map E.disp).sum = u) :
    ∃ z : Diagram (E.batch t u), ok (E.batch t u) z ∧ List.ofFn (E.letter z) = w := by
  have hn : 1 ≤ w.length := by
    cases w with
    | nil => simp at he; omega
    | cons _ _ => simp
  let j : Span t := ⟨w.length,mem_Icc.mpr ⟨hn,
    (length_le E.ht (fun z => E.advance z.1) w).trans_eq he⟩⟩
  let y : E.Raw w.length t u := ⟨w.map Prod.fst, List.length_map _,
    by rw [List.map_map]; exact he,by rw [List.map_map]; exact hu⟩
  let s : Links w.length := fun i => ⟨w[i.val].2,(hw _ i.isLt).trans_lt i.isLt⟩
  refine ⟨⟨j,y,s⟩,fun i => hw i.val i.isLt,?_⟩
  apply List.ext_getElem
  · rw [List.length_ofFn]; rfl
  intro i hi hi'
  rw [List.getElem_ofFn]
  apply Prod.ext
  · change (w.map Prod.fst)[i]'(by simp [hi']) = _
    rw [List.getElem_map]
  · rfl

def atlas (ht : 0 < t) (u : Offset) : Atlas (E.batch t u) E.book u where
  letter := E.letter
  link _ _ := rfl
  localWeight z hz i := by
    let w := List.ofFn (E.letter z)
    have hw : (z.2.2 i).val ≤ (w.take i.val).length := by
      simp only [w,List.length_take,List.length_ofFn,min_eq_left i.isLt.le]
      exact hz i
    have he := E.read_value _ (E.letter z i).1 _ hw
    rw [List.map_take,show w.map Prod.fst = _ from E.plain z] at he
    exact he
  height z _ := by
    change ((List.ofFn (E.letter z)).map (E.height ∘ Prod.fst)).sum = t
    rw [← List.map_map,E.plain]
    exact (show E.Raw z.1.val t u from z.2.1).property.2.1
  shift z _ := by
    change ((List.ofFn (E.letter z)).map (E.shift ∘ Prod.fst)).sum = u
    rw [← List.map_map,E.plain]
    exact (show E.Raw z.1.val t u from z.2.1).property.2.2
  unique z z' _ _ := E.letter_unique z z'
  all w hw he hu _ := E.letter_all ht w hw he hu

end Alphabet
end FieldParity.Local.Renew
#print axioms FieldParity.Local.Renew.Alphabet.atlas
