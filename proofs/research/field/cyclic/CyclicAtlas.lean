import CyclicBook

/-! Match fixed-length link diagrams to finite lists, including
exceptional words. The encoding hypotheses concern individual letters,
admissibility, and one-step weights, never the generating function. -/
noncomputable section
namespace IsingCyclic
open Finset IsingBand WindingBand
open scoped Classical

structure Batch (t : ℕ) where
  M : ℕ
  nz : NeZero M
  size : M ≤ t
  X : Type
  fin : Fintype X
  P : Profile M X
  valid : Valid P

attribute [instance] Batch.nz Batch.fin
variable {I A : Type} [Fintype I] {p : Pole.Law} {t : ℕ} {x : Offset}
variable (G : I → Batch t)

abbrev Diagram := Σ i, (G i).X × Links (G i).M

def ok (z : Diagram G) := linear z.2.2
def divisor (z : Diagram G) := (cuts z.2.2).card
def wt (z : Diagram G) := term (G z.1).P z.2.1 z.2.2
def marked (b : ℕ) := univ.filter fun z : Diagram G => ok G z ∧ divisor G z = b ∧ 0 < wt G z

theorem marked_sum (b : ℕ) : (∑ z ∈ marked G b, wt G z) = ∑ i, rootMass (G i).P b := by
  unfold marked
  rw [sum_filter,Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type,rootMass_eq]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro s _
  simp only [ok,divisor,wt]
  have hn := (G i).valid.nonneg y s
  by_cases h : 0 < term (G i).P y s
  · simp [h]
  · simp [le_antisymm (not_lt.mp h) hn]

theorem plain_by_count (g : Batch t) :
    ∑ y, openWord g.P y = ∑ b ∈ range t, rootMass g.P (b+1) := by
  simp_rw [rootMass_eq,← g.valid.line]
  rw [sum_comm (s := range t)]
  apply sum_congr rfl
  intro y _
  rw [sum_comm (s := range t)]
  apply sum_congr rfl
  intro s _
  by_cases hs : linear s
  · have hp := cut_pos hs
    have hu : (cuts s).card ≤ t := (by simpa using card_le_univ (cuts s) :
      (cuts s).card ≤ g.M).trans g.size
    rw [sum_eq_single_of_mem ((cuts s).card-1) (mem_range.mpr (by omega))]
    · simp [hs,Nat.sub_add_cancel hp]
    · intro i _ hi
      rw [ite_eq_right (by omega)]
  · simp [hs]

structure Atlas (B : Book A p) (x : Offset) where
  letter : ∀ z : Diagram G, Fin (G z.1).M → A
  link : ∀ z i, B.L (letter z i) = (z.2.2 i).val
  localWeight : ∀ z, ok G z → ∀ i,
    read B.L B.f ((List.ofFn (letter z)).take i.val) (letter z i) =
      delta (G z.1).P z.2.1 i (z.2.2 i)
  height : ∀ z, ok G z → ((List.ofFn (letter z)).map B.height).sum = t
  shift : ∀ z, ok G z → ((List.ofFn (letter z)).map B.shift).sum = x
  unique : ∀ z z', ok G z → ok G z' → List.ofFn (letter z) = List.ofFn (letter z') → z = z'
  all : ∀ w, Fits B.L w → (w.map B.height).sum = t → (w.map B.shift).sum = x →
    0 < mass B.L B.f w → ∃ z, ok G z ∧ List.ofFn (letter z) = w

namespace Atlas
variable {G} {B : Book A p} (H : Atlas G B x)
include H

theorem by_number (b : ℕ) : (∑ i, rootMass (G i).P b) = (Pole.blocks p b t).coeff x := by
  rw [← marked_sum, B.convolution]
  have hw (z) (h : ok G z) : mass B.L B.f (List.ofFn (H.letter z)) = wt G z :=
    mass_ofFn _ _ _ (H.localWeight z h)
  have hn (z) (h : ok G z) : num B.L (List.ofFn (H.letter z)) = divisor G z :=
    num_of_linear _ _ h (H.link z)
  have hm (z) : z ∈ marked G b ↔ ok G z ∧ divisor G z = b ∧ 0 < wt G z := by
    simp [marked]
  refine sum_bij (fun z _ => List.ofFn (H.letter z)) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨h₁,h₂,h₃⟩ := (hm z).mp hz
    exact B.mem.mpr ⟨fits_of_linear _ _ h₁ (H.link z),(hn z h₁).trans h₂,H.height z h₁,
      H.shift z h₁,by rwa [hw z h₁]⟩
  · intro z hz z' hz' he
    exact H.unique z z' ((hm z).mp hz).1 ((hm z').mp hz').1 he
  · intro w hw'
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := B.mem.mp hw'
    obtain ⟨z,hz,rfl⟩ := H.all w h₁ h₃ h₄ h₅
    exact ⟨z,(hm z).mpr ⟨hz,(hn z hz).symm.trans h₂,by rwa [← hw z hz]⟩,rfl⟩
  · intro z hz
    exact (hw z ((hm z).mp hz).1).symm

theorem rooted :
    (∑ i, ∑ y, openWord (G i).P y) =
      ∑ b ∈ range t, (Pole.blocks p (b+1) t).coeff x := by
  simp_rw [plain_by_count]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => H.by_number _

theorem unrooted :
    (∑ i, linearSum (G i).P) = (Pole.unrooted p t).coeff x := by
  rw [Pole.unrooted_apply]
  have h i := by_count (G i).P (G i).size
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => by rw [← mul_sum,H.by_number]

end Atlas
end IsingCyclic
#print axioms IsingCyclic.marked_sum
#print axioms IsingCyclic.plain_by_count
#print axioms IsingCyclic.Atlas.by_number
#print axioms IsingCyclic.Atlas.rooted
#print axioms IsingCyclic.Atlas.unrooted

