import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-!
# A finite parity compression for winding costs

Vertices are the connected pieces of a limiting support in individual
closed boxes. Edges are common face ports, with their shifts in the
period lattice. In a family of marked winding walks, retain a smallest
edge set with the same total residue and zero mod-two boundary.

Only the size of the residue group controls the number of visits in
excess of one per active piece. This avoids estimating the number of
multiple cuts by a rectifiability theorem.
-/
noncomputable section
open Finset
open scoped Classical
namespace IsingCost

variable {V E H : Type*} [AddCommGroup H]

/-- A cut edge joins pieces u e and v e and carries a residue h e.
The sign reversal law is needed only on the image of h. -/
structure Network (V E H : Type*) [AddCommGroup H] where
  u : E → V
  v : E → V
  h : E → H
  twice : ∀ e, h e + h e = 0

namespace Network

def delta (a : V) : V → ZMod 2 := fun i => if i=a then 1 else 0

theorem cancel (a : V) : delta a + delta a = 0 := by
  funext i
  simp only [Pi.add_apply,Pi.zero_apply,delta]
  split <;> decide

variable (G : Network V E H)

def incidence (e : E) := delta (G.u e) + delta (G.v e)
def boundary (s : Finset E) := ∑ e ∈ s, G.incidence e
def residue (s : Finset E) := ∑ e ∈ s, G.h e
def active (s : Finset E) := s.image G.u ∪ s.image G.v

theorem mem_active {s : Finset E} {a : V} :
    a ∈ G.active s ↔ ∃ e ∈ s, G.u e = a ∨ G.v e = a := by
  simp only [active,mem_union,mem_image]
  constructor
  · rintro (⟨e,h,k⟩ | ⟨e,h,k⟩)
    · exact ⟨e,h,.inl k⟩
    · exact ⟨e,h,.inr k⟩
  · rintro ⟨e,h,k|k⟩
    · exact .inl ⟨e,h,k⟩
    · exact .inr ⟨e,h,k⟩

theorem inactive {s : Finset E} {a : V} (ha : a ∉ G.active s) : G.boundary s a = 0 := by
  rw [boundary,Finset.sum_apply]
  apply sum_eq_zero
  intro e he
  have h : ¬(G.u e = a ∨ G.v e = a) := fun h => ha ((G.mem_active).mpr ⟨e,he,h⟩)
  simp [incidence,delta,Ne.symm (not_or.mp h).1,Ne.symm (not_or.mp h).2]

theorem active_mono {s t : Finset E} (hst : s ⊆ t) : G.active s ⊆ G.active t :=
  union_subset_union (image_mono G.u hst) (image_mono G.v hst)

theorem sub_boundary {s t : Finset E} (ht : t ⊆ s) :
    G.boundary (s \ t) = G.boundary s - G.boundary t :=
  sum_sdiff_eq_sub ht

theorem sub_residue {s t : Finset E} (ht : t ⊆ s) :
    G.residue (s \ t) = G.residue s - G.residue t :=
  sum_sdiff_eq_sub ht

theorem boundary_erase {s : Finset E} {e : E} (he : e ∈ s) :
    G.boundary (s.erase e) + G.incidence e = G.boundary s :=
  sum_erase_add _ _ he

theorem residue_erase {s : Finset E} {e : E} (he : e ∈ s) :
    G.residue (s.erase e) + G.h e = G.residue s :=
  sum_erase_add _ _ he

/-- No nonempty subcollection can be removed without changing the data. -/
def Reduced (s : Finset E) : Prop :=
  ∀ t ⊆ s, G.boundary t = 0 → G.residue t = 0 → t = ∅

theorem reduce (s : Finset E) :
    ∃ t ⊆ s, G.boundary t = G.boundary s ∧ G.residue t = G.residue s ∧ G.Reduced t := by
  let F := s.powerset.filter fun t => G.boundary t = G.boundary s ∧ G.residue t = G.residue s
  have hs : s ∈ F := by simp [F]
  obtain ⟨t,ht,hm⟩ := F.exists_min_image Finset.card ⟨s,hs⟩
  obtain ⟨hts,hb,hr⟩ := mem_filter.mp ht
  have hsub := mem_powerset.mp hts
  refine ⟨t,hsub,hb,hr,?_⟩
  intro r hrt h₁ h₂
  have hh : t \ r ∈ F := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (sdiff_subset.trans hsub),?_⟩
    rw [G.sub_boundary hrt,G.sub_residue hrt,h₁,h₂,hb,hr]
    simp
  have h := hm _ hh
  have hc := card_sdiff_add_card_eq_card hrt
  exact card_eq_zero.mp (by omega)

private theorem pair_sum {B : Type*} [AddCommGroup B] (f : E → B)
    (hf : ∀ e, f e + f e = 0) (s : Finset E) :
    (∑ e ∈ s, f e) + (∑ e ∈ s, f e) = 0 := by
  rw [← sum_add_distrib]
  exact sum_eq_zero fun e _ => hf e

private theorem difference_sum {B : Type*} [AddCommGroup B] (f : E → B)
    (hf : ∀ e, f e + f e = 0) {a b : Finset E}
    (h : ∑ e ∈ a, f e = ∑ e ∈ b, f e) :
    ∑ e ∈ (a \ b) ∪ (b \ a), f e = 0 := by
  have hd : Disjoint (a \ b) (b \ a) := by
    rw [disjoint_left]
    exact fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  rw [sum_union hd]
  have ha : a \ b = a \ (a ∩ b) := by ext; simp
  have hb : b \ a = b \ (a ∩ b) := by ext; simp
  rw [ha,hb,sum_sdiff_eq_sub inter_subset_left,sum_sdiff_eq_sub inter_subset_right,h,
    sub_add_sub_comm,pair_sum f hf,pair_sum f hf,sub_zero]

theorem reduced_injective {s a b : Finset E} (hs : G.Reduced s)
    (ha : a ⊆ s) (hb : b ⊆ s) (he : G.boundary a = G.boundary b)
    (hr : G.residue a = G.residue b) : a = b := by
  have hi (e : E) : G.incidence e + G.incidence e = 0 := by
    unfold incidence
    rw [add_add_add_comm,cancel,cancel,add_zero]
  have ht := hs ((a \ b) ∪ (b \ a))
    (union_subset (sdiff_subset.trans ha) (sdiff_subset.trans hb))
    (difference_sum G.incidence hi he) (difference_sum G.h G.twice hr)
  ext e
  have hn : e ∉ (a \ b) ∪ (b \ a) := by rw [ht]; simp
  simp only [mem_union,mem_sdiff] at hn
  tauto

/-- The number of crossings in excess of the number of active pieces is
bounded by log₂ of the size of the period quotient. -/
theorem excess [Fintype H] {d : ℕ} (hd : Fintype.card H ≤ 2^d) {s : Finset E} (hs : G.Reduced s) :
    s.card ≤ (G.active s).card + d := by
  let code := fun t : Finset E => ((fun x : G.active s => G.boundary t x.1), G.residue t)
  have hi : Set.InjOn code (s.powerset : Set (Finset E)) := by
    intro a ha b hb h
    have ha' := mem_powerset.mp ha
    have hb' := mem_powerset.mp hb
    apply G.reduced_injective hs ha' hb' _ (congrArg Prod.snd h)
    funext i
    by_cases hx : i ∈ G.active s
    · exact congrFun (congrArg Prod.fst h) ⟨i,hx⟩
    have h₁ : i ∉ G.active a := fun k => hx (G.active_mono ha' k)
    have h₂ : i ∉ G.active b := fun k => hx (G.active_mono hb' k)
    rw [G.inactive h₁,G.inactive h₂]
  have h := card_le_card_of_injOn (t:=univ) code (fun _ _ => mem_univ _) hi
  rw [card_powerset,card_univ,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_coe,ZMod.card] at h
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  rw [pow_add]
  exact h.trans (Nat.mul_le_mul_left _ hd)

theorem incident {a b : V} {s : Finset E}
    (h : G.boundary s = delta a + delta b) (hab : a ≠ b) :
    ∃ e ∈ s, G.u e = a ∨ G.v e = a := by
  apply G.mem_active.mp
  by_contra hna
  have hh := G.inactive hna
  rw [h] at hh
  simp [delta,hab] at hh

theorem remove_edge {s : Finset E} {e : E} (hs : G.boundary s = 0) (he : e ∈ s) :
    G.boundary (s.erase e) = delta (G.v e) + delta (G.u e) := by
  apply add_right_cancel (b:=G.incidence e)
  rw [G.boundary_erase he,hs]
  unfold incidence
  rw [add_comm (delta (G.u e)),add_add_add_comm,cancel,cancel,add_zero]

def mult (a : V) (e : E) : ℝ :=
  (if G.u e = a then 1 else 0) + (if G.v e = a then 1 else 0)

theorem mult_nonneg (a : V) (e : E) : 0 ≤ G.mult a e := by
  unfold mult
  split_ifs <;> norm_num

theorem mult_ge {a : V} {e : E} (h : G.u e = a ∨ G.v e = a) : 1 ≤ G.mult a e := by
  unfold mult
  split_ifs <;> norm_num
  tauto

theorem twice_active {s : Finset E} (hs : G.boundary s = 0) {a : V}
    (ha : a ∈ G.active s) : 2 ≤ ∑ e ∈ s, G.mult a e := by
  obtain ⟨e,he,h⟩ := G.mem_active.mp ha
  rw [← add_sum_erase _ _ he]
  by_cases huv : G.v e = G.u e
  · have hh : G.v e = a := by rcases h with h|h; exact huv.trans h; exact h
    have hi := huv.symm.trans hh
    have hp := sum_nonneg (s:=s.erase e) (fun i _ => G.mult_nonneg a i)
    have hm : G.mult a e = 2 := by norm_num [mult,hi,hh]
    linarith
  have hb := G.remove_edge hs he
  have ht : ∃ j ∈ s.erase e, G.u j = a ∨ G.v j = a := by
    rcases h with h|h
    · rw [← h]
      rw [add_comm] at hb
      exact G.incident hb (Ne.symm huv)
    · rw [← h]
      exact G.incident hb huv
  obtain ⟨j,hj,hj'⟩ := ht
  have hx := (G.mult_ge hj').trans (single_le_sum (fun i _ => G.mult_nonneg a i) hj)
  linarith [G.mult_ge h]

def fee (D : V → ℝ) (e : E) := (D (G.u e) + D (G.v e))/2
def cost (D : V → ℝ) (s : Finset E) := ∑ e ∈ s, G.fee D e

theorem cost_nonneg {D : V → ℝ} (hp : ∀ v, 0 ≤ D v) (s : Finset E) :
    0 ≤ G.cost D s := sum_nonneg fun e _ => div_nonneg (add_nonneg (hp _) (hp _)) (by norm_num)

theorem total {s : Finset E} (hs : G.boundary s = 0) {D : V → ℝ}
    (hp : ∀ v, 0 ≤ D v) : ∑ v ∈ G.active s, D v ≤ G.cost D s := by
  have h (v : V) (hv : v ∈ G.active s) :
      D v ≤ ∑ e ∈ s, G.mult v e * (D v / 2) := by
    rw [← sum_mul]
    nlinarith only [mul_le_mul_of_nonneg_right (G.twice_active hs hv) (hp v)]
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_comm]
  unfold cost
  apply sum_congr rfl
  intro e he
  have hu : G.u e ∈ G.active s := G.mem_active.mpr ⟨_,he,.inl rfl⟩
  have hv : G.v e ∈ G.active s := G.mem_active.mpr ⟨_,he,.inr rfl⟩
  simp [mult,add_mul,ite_mul,sum_add_distrib,hu,hv,fee,add_div]

/-- Every repeated visit costs at most the box diameter a. The first
visit to each component is charged only its own diameter. -/
theorem cost_bound [Fintype H] {d : ℕ} (hd : Fintype.card H ≤ 2^d) {s : Finset E}
    (hr : G.Reduced s) (hs : G.boundary s = 0)
    {a : ℝ} (ha : 0 ≤ a) {D : V → ℝ} (hp : ∀ v, D v ≤ a) :
    G.cost D s ≤ (∑ v ∈ G.active s, D v) + d*a := by
  have h := G.total hs (D:=fun v => a-D v) (fun v => sub_nonneg.mpr (hp v))
  have hk : G.cost (fun v => a-D v) s = s.card*a - G.cost D s := by
    calc
      _ = ∑ i ∈ s, (a-G.fee D i) := by
        apply sum_congr rfl
        intro i _
        unfold fee
        ring
      _ = _ := by simp [sum_sub_distrib,cost]
  rw [hk,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  have hc : (s.card : ℝ) ≤ (G.active s).card + (d : ℝ) := by
    exact_mod_cast G.excess hd hr
  linarith [mul_le_mul_of_nonneg_right hc ha]

end Network
end IsingCost

#print axioms IsingCost.Network.reduce
#print axioms IsingCost.Network.reduced_injective
#print axioms IsingCost.Network.excess
#print axioms IsingCost.Network.twice_active
#print axioms IsingCost.Network.cost_bound
