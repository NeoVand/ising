import CyclicCharge
import PoleCone

/-! Finite dictionaries of positive-mass decorated words at given
displacement. The law only specifies the weight for a single block. -/
noncomputable section
namespace IsingCyclic
open Finset IsingBand WindingBand
open scoped Classical

variable {A : Type} {p : Pole.Law}

structure Book (A : Type) (p : Pole.Law) where
  L : A → ℕ
  f : List A → A → ℝ
  height : A → ℕ
  shift : A → Offset
  nonneg : ∀ h x, 0 ≤ f h x
  advance : ∀ x, 0 < height x
  words : ℕ → ℕ → Offset → Finset (List A)
  mem : ∀ {b t x w}, w ∈ words b t x ↔ Fits L w ∧ num L w = b ∧
    (w.map height).sum = t ∧ (w.map shift).sum = x ∧ 0 < mass L f w
  law : ∀ j u, (p j).coeff u = ∑ w ∈ words 1 j u, mass L f w

namespace Book
variable (B : Book A p) {j t b : ℕ} {u x : Offset}

theorem support {w : List A} (hw : w ∈ B.words 1 j u) : u ∈ (p j).coeff.support := by
  apply Finsupp.mem_support_iff.mpr
  rw [B.law]
  exact ne_of_gt (sum_pos (fun i hi => (B.mem.mp hi).2.2.2.2) ⟨w,hw⟩)

theorem empty (t : ℕ) (x : Offset) :
    (Pole.blocks p 0 t).coeff x = ∑ w ∈ B.words 0 t x, mass B.L B.f w := by
  rw [Pole.block_zero]
  have h (w) : w ∈ B.words 0 t x ↔ w = [] ∧ t = 0 ∧ x = 0 := by
    rw [B.mem]
    constructor
    · rintro ⟨h₁,h₂,h₃,h₄,_⟩
      have hw : w = [] := by
        by_contra hn
        have := h₁.one hn
        omega
      subst w
      simp_all
    · rintro ⟨rfl,rfl,rfl⟩
      simp [Fits,num,mass,run]
  split
  · rename_i he
    rw [show B.words 0 t x = {[]} by ext; rw [h];simp [he.1,he.2]]
    simp [mass,run]
  · rename_i hn
    rw [show B.words 0 t x = ∅ by ext; simp [h,hn],sum_empty]

abbrev Entry (A : Type) := Σ _ : ℕ, Σ _ : Offset, List A × List A

def pairs (b t : ℕ) (x : Offset) : Finset (Entry A) :=
  (range (t+1)).sigma (fun j => (p j).coeff.support.sigma fun u =>
    B.words 1 j u ×ˢ B.words b (t-j) (-u+x))

theorem pair_mem {r s : List A} :
    (⟨j,u,r,s⟩ : Entry A) ∈ B.pairs b t x ↔ j ≤ t ∧
      r ∈ B.words 1 j u ∧ s ∈ B.words b (t-j) (-u+x) := by
  simp only [pairs,mem_sigma,mem_product,mem_range,Nat.lt_succ_iff]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,B.support h.2.1,h.2⟩⟩

theorem join_pairs (b t : ℕ) (x : Offset) :
    (∑ z ∈ B.pairs b t x, mass B.L B.f z.2.2.1 * mass B.L B.f z.2.2.2) =
      ∑ w ∈ B.words (b+1) t x, mass B.L B.f w := by
  refine sum_bij (fun z _ => z.2.2.1 ++ z.2.2.2) ?_ ?_ ?_ ?_
  · rintro ⟨j,u,r,s⟩ h
    obtain ⟨hj,hr,hs⟩ := B.pair_mem.mp h
    obtain ⟨hr,h₁,h₂,h₃,h₄⟩ := B.mem.mp hr
    obtain ⟨hs,h₅,h₆,h₇,h₈⟩ := B.mem.mp hs
    apply B.mem.mpr
    change Fits B.L (r++s) ∧ _
    exact ⟨hr.join hs,by rw [hs.plus,h₁,h₅,add_comm],
      by simp [List.map_append,List.sum_append,h₂,h₆,Nat.add_sub_of_le hj],
      by simp [List.map_append,List.sum_append,h₃,h₇],
      by rw [mass_append hs];exact mul_pos h₄ h₈⟩
  · rintro ⟨j,u,r,s⟩ h ⟨j',u',r',s'⟩ h' he
    obtain ⟨_,hr,hs⟩ := B.pair_mem.mp h
    obtain ⟨_,hr',hs'⟩ := B.pair_mem.mp h'
    obtain ⟨_,h₁,h₂,h₃,_⟩ := B.mem.mp hr
    obtain ⟨_,h₁',h₂',h₃',_⟩ := B.mem.mp hr'
    obtain ⟨rfl,rfl⟩ := first_same h₁ h₁' (B.mem.mp hs).1 (B.mem.mp hs').1 he
    rw [← h₂,← h₃,← h₂',← h₃']
  · intro w hw
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := B.mem.mp hw
    obtain ⟨r,s,rfl,hr,hn,hs⟩ := first_exists h₁ (by omega)
    simp only [List.map_append,List.sum_append] at h₃ h₄
    rw [mass_append hs] at h₅
    rw [hs.plus,hn] at h₂
    refine ⟨⟨(r.map B.height).sum,(r.map B.shift).sum,r,s⟩,B.pair_mem.mpr ⟨by omega,
      B.mem.mpr ⟨hr,hn,rfl,rfl,?_⟩,
      B.mem.mpr ⟨hs,by omega,by omega,by rw [← h₄,neg_add_cancel_left],?_⟩⟩,rfl⟩
    · exact pos_of_mul_pos_left h₅ (mass_nonneg _ B.nonneg _)
    · exact pos_of_mul_pos_right h₅ (mass_nonneg _ B.nonneg _)
  · rintro ⟨j,u,r,s⟩ h
    exact (mass_append (B.mem.mp (B.pair_mem.mp h).2.2).1 _ _).symm

theorem convolution (b t : ℕ) (x : Offset) :
    (Pole.blocks p b t).coeff x = ∑ w ∈ B.words b t x, mass B.L B.f w := by
  induction b generalizing t x with
  | zero => exact B.empty t x
  | succ b ih =>
    rw [Pole.block_step,← B.join_pairs,pairs,sum_sigma]
    apply sum_congr rfl
    intro j _
    rw [sum_sigma]
    apply sum_congr rfl
    intro u _
    rw [B.law,ih,sum_mul_sum,sum_product]

end Book
end IsingCyclic
#print axioms IsingCyclic.Book.support
#print axioms IsingCyclic.Book.empty
#print axioms IsingCyclic.Book.pair_mem
#print axioms IsingCyclic.Book.join_pairs
#print axioms IsingCyclic.Book.convolution

