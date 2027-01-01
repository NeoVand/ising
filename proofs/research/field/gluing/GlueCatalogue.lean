import GlueComponent

/-! Count the actual odd roots whose component sets occur in a finite
catalogue. The excluded roots are charged once, independently of their
size and of the number of labels a ring can carry. -/
noncomputable section
namespace FieldGlue
open Finset FieldParity IsingCover
open scoped Classical
variable {V E I : Type} {R : I → Type} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : Graph V E) (f : Mask E) (D : (Σ i, R i) → V → Bool)

def has (i : I) (r : R i) (z : Config V E) :=
  ∃ k ∈ Local.odd G z f, mark G z k = D ⟨i,r⟩

def omitted (z : Config V E) :=
  (Local.odd G z f).filter fun k => ¬∃ i, mark G z k = D i

theorem mark_unique {z : Config V E} {r r' : V} (hr : r ∈ Local.odd G z f) (_hr' : r' ∈ Local.odd G z f) (h : mark G z r = mark G z r') : r = r' := by
  have hs := ((Local.mem_odd G z f r).mp hr).1.1
  have h' := congrFun h r
  simp [mark,hs] at h'
  exact h'

theorem witness (z : Config V E) (i : I) (r : R i) :
    (if has G f D i r z then 1 else 0) =
    ∑ k ∈ Local.odd G z f, if mark G z k = D ⟨i,r⟩ then 1 else 0 := by
  split
  · rename_i h
    obtain ⟨k,hk,he⟩ := h
    rw [sum_eq_single_of_mem k hk,ite_eq_left he]
    intro l hl hn
    exact ite_eq_right (fun h => hn (mark_unique G f hl hk (h.trans he.symm)))
  · rename_i h
    exact (sum_eq_zero fun k hk => ite_eq_right (fun he => h ⟨k,hk,he⟩)).symm

variable [Fintype I] [∀ i, Fintype (R i)]
def regularCount (z : Config V E) :=
  ∑ i, ∑ r, if has G f D i r z then 1 else 0

theorem split_count (hd : Function.Injective D) (z : Config V E) :
    regularCount G f D z + (omitted G f D z).card = (Local.odd G z f).card := by
  unfold regularCount omitted
  simp_rw [witness]
  rw [← Fintype.sum_sigma' (fun i (r : R i) =>
    ∑ k ∈ Local.odd G z f, if mark G z k = D ⟨i,r⟩ then 1 else 0),sum_comm]
  have h (k : V) : (∑ i : Σ i, R i, if mark G z k = D i then 1 else 0) =
      if ∃ i, mark G z k = D i then 1 else 0 := by
    split
    · rename_i h
      obtain ⟨i,hi⟩ := h
      rw [sum_eq_single_of_mem i (mem_univ _),ite_eq_left hi]
      intro j _ hj
      exact ite_eq_right (fun he => hj (hd (he.symm.trans hi)))
    · rename_i h
      exact sum_eq_zero fun i _ => ite_eq_right (fun he => h ⟨i,he⟩)
  simp_rw [h]
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  convert card_filter_add_card_filter_not (s := Local.odd G z f)
    (fun k => ∃ i, mark G z k = D i) using 1
  congr 2
  ext
  simp

end FieldGlue
#print axioms FieldGlue.mark_unique
#print axioms FieldGlue.witness
#print axioms FieldGlue.split_count

