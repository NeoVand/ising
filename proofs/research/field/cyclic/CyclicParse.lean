import CyclicCount

/-! A decorated letter has a prescribed left reach. A valid word fits
inside its own left endpoint. Every valid nonempty word has a unique first
block and remaining valid suffix, and each step removes one free cut. -/
noncomputable section
namespace IsingCyclic
open Finset
open scoped Classical
variable {A : Type} {L : A → ℕ} {u v w : List A}

def Fits (L : A → ℕ) (w : List A) : Prop :=
  ∀ i (hi : i < w.length), L w[i] ≤ i

def num (L : A → ℕ) (w : List A) :=
  ∑ i ∈ range w.length, if Fits L (w.drop i) then 1 else 0

theorem Fits.nil (L : A → ℕ) : Fits L [] := by simp [Fits]

theorem Fits.pre (h : Fits L (u++v)) : Fits L u := by
  intro i hi
  have h' := h i (by simp; omega)
  rwa [List.getElem_append_left hi] at h'

theorem Fits.join (hu : Fits L u) (hv : Fits L v) : Fits L (u++v) := by
  intro i hi
  by_cases h : i < u.length
  · rw [List.getElem_append_left h]
    exact hu i h
  · rw [List.getElem_append_right (le_of_not_gt h)]
    exact (hv (i-u.length) (by simp at hi; omega)).trans (Nat.sub_le _ _)

theorem num_cons (L : A → ℕ) (x : A) (w : List A) :
    num L (x::w) = (if Fits L (x::w) then 1 else 0) + num L w := by
  unfold num
  rw [List.length_cons,sum_range_succ']
  simp only [List.drop_succ_cons,List.drop_zero,add_comm]

theorem Fits.one (h : Fits L w) (hw : w ≠ []) : 1 ≤ num L w := by
  cases w with
  | nil => contradiction
  | cons x w => rw [num_cons,ite_eq_left h];omega

theorem Fits.plus (hv : Fits L v) (u : List A) :
    num L (u++v) = num L u + num L v := by
  induction u with
  | nil => simp [num]
  | cons x u ih =>
    have hiff : Fits L (x::(u++v)) ↔ Fits L (x::u) :=
      ⟨fun k => Fits.pre (u := x::u) (v := v) k, fun k => k.join hv⟩
    rw [List.cons_append,num_cons,num_cons L x u,ih,hiff,add_assoc]

theorem find_suffix (h : 0 < num L w) :
    ∃ u v, w = u++v ∧ Fits L v ∧ v ≠ [] := by
  induction w with
  | nil => simp [num] at h
  | cons x w ih =>
    by_cases hx : Fits L (x::w)
    · exact ⟨[],x::w,rfl,hx,by simp⟩
    rw [num_cons,ite_eq_right hx,zero_add] at h
    obtain ⟨u,v,rfl,hv,hne⟩ := ih h
    exact ⟨x::u,v,rfl,hv,hne⟩

theorem first_exists {w : List A} (hw : Fits L w) (hn : 0 < num L w) :
    ∃ u v, w = u++v ∧ Fits L u ∧ num L u = 1 ∧ Fits L v := by
  induction w using WellFounded.induction (measure (fun w : List A => w.length)).wf with
  | h w ih =>
  by_cases hi : num L w = 1
  · exact ⟨w,[],by simp,hw,hi,Fits.nil _⟩
  cases w with
  | nil => simp [num] at hn
  | cons x w =>
    have h : 0 < num L w := by
      rw [num_cons,ite_eq_left hw] at hi
      omega
    obtain ⟨u,v,rfl,hv,hne⟩ := find_suffix h
    have hx : Fits L (x::u) := Fits.pre (u := x::u) (v := v) hw
    have hv' := List.length_pos_iff_ne_nil.mpr hne
    obtain ⟨r,s,h',hr,hn',hs⟩ := ih (x::u) (by change (x::u).length < (x::(u++v)).length;simp;omega) hx (hx.one (by simp))
    exact ⟨r,s++v,by rw [← List.append_assoc,← h'];rfl,hr,hn',hs.join hv⟩


theorem first_same {u' v' : List A} (hu : num L u = 1) (hu' : num L u' = 1)
    (hv : Fits L v) (hv' : Fits L v') (he : u++v = u'++v') : u = u' ∧ v = v' := by
  rcases List.append_eq_append_iff.mp he with ⟨r,rfl,rfl⟩ | ⟨r,rfl,rfl⟩
  · by_cases h : r = []
    · simp [h]
    have hp := hv.pre.one h
    rw [hv.pre.plus,hu] at hu'
    omega
  · by_cases h : r = []
    · simp [h]
    have hp := hv'.pre.one h
    rw [hv'.pre.plus,hu'] at hu
    omega

variable {M : ℕ} [NeZero M]

omit [NeZero M] in
theorem fits_of_linear (l : Fin M → A) (s : Links M) (h : linear s)
    (e : ∀ i, L (l i) = (s i).val) : Fits L (List.ofFn l) := by
  intro i hi
  rw [List.getElem_ofFn,e]
  exact h _

theorem num_of_linear (l : Fin M → A) (s : Links M) (h : linear s)
    (e : ∀ i, L (l i) = (s i).val) :
    num L (List.ofFn l) = (cuts s).card := by
  have hiff (j : Fin M) : Fits L ((List.ofFn l).drop j.val) ↔ j ∈ cuts s := by
    rw [cut_iff s h]
    constructor
    · intro hj k hk
      have hi := hj (k.val-j.val) (by simp;omega)
      rw [List.getElem_drop,List.getElem_ofFn,e] at hi
      have he : j.val+(k.val-j.val) = k.val := Nat.add_sub_of_le hk
      simp only [he] at hi
      change (s k).val ≤ k.val-j.val at hi
      omega
    · intro hj i hi
      rw [List.getElem_drop,List.getElem_ofFn,e]
      simp at hi
      have h' := hj ⟨j.val+i,by omega⟩ (by change j.val ≤ j.val+i;omega)
      exact Nat.le_of_add_le_add_right (h'.trans_eq (Nat.add_comm j.val i))
  unfold num
  rw [List.length_ofFn,← Fin.sum_univ_eq_sum_range]
  simp_rw [hiff]
  simp

end IsingCyclic
#print axioms IsingCyclic.Fits.nil
#print axioms IsingCyclic.Fits.pre
#print axioms IsingCyclic.Fits.join
#print axioms IsingCyclic.num_cons
#print axioms IsingCyclic.Fits.one
#print axioms IsingCyclic.Fits.plus
#print axioms IsingCyclic.find_suffix
#print axioms IsingCyclic.first_exists
#print axioms IsingCyclic.first_same
#print axioms IsingCyclic.fits_of_linear
#print axioms IsingCyclic.num_of_linear

