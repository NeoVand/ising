import SpinParam
import Mathlib.Data.Fintype.Sum

open Finset
noncomputable section
namespace Spin

/-! # Gluing slabs

An additional front layer creates one occupied vertical edge for each
simultaneous occupation of the two copies of the same site. -/

structure Plane (T : Type) extends Net T where
  width : ∀ i, (adj i).card ≤ 4

structure Stack (V T : Type) [DecidableEq T] extends Slab V T where
  support : ∀ j, (∀ i, layer i ≠ j) → g j = 0
  room : ∀ i, (net.adj (layer i)).card ≤ 5

variable {T V : Type} [DecidableEq V] [DecidableEq T] [Fintype T]

def initial (P : Plane T) : Stack T T where
  net := P.toNet
  g := single
  bit := fun i => .inr ⟨i,rfl⟩
  layer := Function.Embedding.refl _
  reads := fun _ => rfl
  support := fun j h => False.elim (h j rfl)
  room := fun i => (P.width i).trans (by decide)

def incoming (D : Stack V T) (j : V) := univ.filter (fun i => D.layer i = j)

theorem incoming_hit (D : Stack V T) (i : T) :
    incoming D (D.layer i) = {i} := by
  ext j
  simp [incoming, D.layer.injective.eq_iff]

theorem incoming_miss (D : Stack V T) (j : V) (h : ∀ i, D.layer i ≠ j) :
    incoming D j = ∅ := by ext i; simp [incoming, h]

def attachAdj (P : Plane T) (D : Stack V T) : T ⊕ V → Finset (T ⊕ V)
  | .inl i => (P.adj i).disjSum {D.layer i}
  | .inr j => (incoming D j).disjSum (D.net.adj j)

def attachNet (P : Plane T) (D : Stack V T) : Net (T ⊕ V) where
  adj := attachAdj P D
  symm := by
    intro i j
    cases i <;> cases j <;> simp only [attachAdj, inl_mem_disjSum, inr_mem_disjSum]
    · exact P.symm _ _
    · simp [incoming, eq_comm]
    · simp [incoming, eq_comm]
    · exact D.net.symm _ _
  loop := by
    intro i
    cases i with
    | inl i => simpa only [attachAdj, inl_mem_disjSum] using P.loop i
    | inr i => simpa only [attachAdj, inr_mem_disjSum] using D.net.loop i
  degree := by
    intro i
    cases i with
    | inl i =>
      simp only [attachAdj, card_disjSum, card_singleton]
      have := P.width i
      omega
    | inr i =>
      simp only [attachAdj, card_disjSum]
      by_cases h : ∃ j, D.layer j = i
      · obtain ⟨j,rfl⟩ := h
        rw [incoming_hit, card_singleton]
        have := D.room j
        omega
      · rw [incoming_miss D i (not_exists.mp h), card_empty, zero_add]
        exact D.net.degree _

def attachStack (P : Plane T) (D : Stack V T) : Stack (T ⊕ V) T where
  net := attachNet P D
  g := Sum.elim single (fun _ => 0)
  bit := by
    intro i
    cases i with
    | inl i => exact .inr ⟨i,rfl⟩
    | inr _ => exact .inl rfl
  layer := Function.Embedding.inl
  reads := fun _ => rfl
  support := by
    intro i h
    cases i with
    | inl i => exact False.elim (h i rfl)
    | inr _ => rfl
  room := by
    intro i
    change #((P.adj i).disjSum ({D.layer i} : Finset V)) ≤ 5
    rw [card_disjSum, card_singleton]
    have := P.width i
    omega

omit [Fintype T] in
theorem cross_inter (A B : Finset T) (S U : Finset V) :
    A.disjSum S ∩ B.disjSum U = (A ∩ B).disjSum (S ∩ U) := by
  ext t
  cases t <;> simp

theorem edges_back (P : Plane T) (D : Stack V T) (S : Finset V) :
    edges (attachNet P D) ((∅ : Finset T).disjSum S) = edges D.net S := by
  unfold edges
  rw [sum_disjSum, sum_empty, zero_add]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  change #((incoming D i).disjSum (D.net.adj i) ∩ (∅ : Finset T).disjSum S) = _
  rw [cross_inter, card_disjSum, inter_empty, card_empty, zero_add]

def links (D : Stack V T) (A : Finset T) (S : Finset V) :=
  ∑ i ∈ A, if D.layer i ∈ S then 1 else 0

theorem edges_glue (P : Plane T) (D : Stack V T) (A : Finset T) (S : Finset V) :
    edges (attachNet P D) (A.disjSum S) =
      edges P.toNet A + edges D.net S + links D A S := by
  induction A using Finset.induction_on with
  | empty =>
    rw [edges_back]
    simp [edges, links]
  | @insert i A hi ih =>
    have he : (insert i A).disjSum S = insert (Sum.inl i) (A.disjSum S) := by
      ext t
      cases t <;> simp
    have hadj : (attachNet P D).adj (.inl i) = (P.adj i).disjSum {D.layer i} := rfl
    have hh : #(({D.layer i} : Finset V) ∩ S) = if D.layer i ∈ S then 1 else 0 := by
      rw [← filter_mem_eq_inter, card_filter, sum_singleton]
    rw [he, edges_add _ _ _ (by simp [hi]), edges_add _ _ _ hi, hadj,
      cross_inter, card_disjSum, hh, ih]
    unfold links
    rw [sum_insert hi]
    omega

omit [Fintype T] in
theorem link_weight (D : Stack V T) (u : ℝ) (A : Finset T) (S : Finset V) :
    (∏ j ∈ S, (1+u*D.g j A)) = (1+u)^links D A S := by
  have hg (j : V) : 1+u*D.g j A =
      ∏ i ∈ A, (if D.layer i = j then 1+u else 1) := by
    by_cases h : ∃ i, D.layer i = j
    · obtain ⟨i, rfl⟩ := h
      rw [D.reads]
      simp [D.layer.injective.eq_iff, single, hit]
      split <;> simp
    · simp [D.support j (not_exists.mp h), not_exists.mp h]
  simp_rw [hg]
  rw [prod_comm]
  unfold links
  rw [← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun i _ => ?_
  simp

theorem weight_glue (P : Plane T) (D : Stack V T) (u z : ℝ)
    (x A : Finset T) (S : Finset V) :
    wt (attachNet P D) (attachStack P D).g u z x (A.disjSum S) =
    wt P.toNet single u z x A * wt D.net D.g u z A S := by
  unfold wt
  rw [edges_glue, card_disjSum, prod_disjSum, link_weight]
  have h1 (i : T) : (attachStack P D).g (.inl i) x = single i x := rfl
  have h2 (j : V) : (attachStack P D).g (.inr j) x = 0 := rfl
  simp only [h1, h2, mul_zero, add_zero, prod_const_one, pow_add]
  ring

variable [Fintype V]

omit [DecidableEq V] [DecidableEq T] in
theorem split_sum (f : Finset (T ⊕ V) → ℝ) :
    ∑ S, f S = ∑ A : Finset T, ∑ B : Finset V, f (A.disjSum B) := by
  rw [← Fintype.sum_prod_type']
  symm
  refine sum_bij' (fun x _ => x.1.disjSum x.2) (fun A _ => (A.toLeft,A.toRight))
    (by simp) (by simp) (by simp) (by simp [toLeft_disjSum_toRight]) (by intros; rfl)

theorem part_glue (P : Plane T) (D : Stack V T) (u z : ℝ) (x : Finset T) :
    part (attachStack P D).net (attachStack P D).g u z x =
    ∑ A, wt P.toNet single u z x A * part D.net D.g u z A := by
  unfold part
  rw [split_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun S _ => weight_glue P D u z x A S

theorem law_glue (P : Plane T) (D : Stack V T) (u z : ℝ) (x : Finset T) (f : Fn T) :
    law (attachStack P D).toSlab u z f x =
    ∑ A, f A * (wt P.toNet single u z x A * part D.net D.g u z A /
       part (attachStack P D).net (attachStack P D).g u z x) := by
  unfold law
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [split_sum]
  refine sum_congr rfl fun A _ => ?_
  have h (S : Finset V) :
      readLayer (attachStack P D).toSlab (A.disjSum S) = A := by
    ext i
    change i ∈ univ.filter (fun j => Sum.inl j ∈ A.disjSum S) ↔ _
    simp
  conv_rhs => arg 2; arg 1; arg 2; unfold part
  simp only [div_eq_mul_inv, mul_sum, sum_mul]
  refine sum_congr rfl fun S _ => ?_
  rw [h, show (attachStack P D).net = attachNet P D from rfl, weight_glue]

end Spin

#print axioms Spin.incoming_hit
#print axioms Spin.incoming_miss
#print axioms Spin.cross_inter
#print axioms Spin.edges_back
#print axioms Spin.edges_glue
#print axioms Spin.link_weight
#print axioms Spin.weight_glue
#print axioms Spin.split_sum
#print axioms Spin.part_glue
#print axioms Spin.law_glue
