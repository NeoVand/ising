import CyclicPower

/-! Uniformly bounded open-word sums imply the truncated one-block
laws are all subprobabilities. Hence the input is needed only for open
words, and no bound on an unknown transform is imposed here. -/
noncomputable section
namespace IsingCyclic
open Finset WindingBand IsingBand Real Filter Topology
open scoped Classical

variable {p : Pole.Law} {B : ℕ}

/-- An enumeration of every open word, with the independent open
connection bound supplied at its endpoint. -/
structure OpenAt (p : Pole.Law) (t : ℕ) (x : Offset) where
  I : Type
  fi : Fintype I
  A : Type
  G : I → Batch t
  B : Book A p
  all : Atlas G B x
  bound : (∑ i, openBatch (G i)) ≤ 1

attribute [instance] OpenAt.fi

def OpenEndpoints (p : Pole.Law) : Prop :=
  ∀ t, 0 < t → ∀ x, Nonempty (OpenAt p t x)

theorem high_block (hp : Pole.Positive p) (b t : ℕ) (h : t < b) :
    Pole.blocks p b t = 0 := by
  induction b generalizing t with
  | zero => omega
  | succ b ih =>
    rw [Pole.blocks]
    apply sum_eq_zero
    intro j hmem
    have hj' := mem_range.mp hmem
    by_cases hj : j = 0
    · rw [hj,hp.no_zero,zero_mul]
    rw [ih (t-j) (by omega),mul_zero]

theorem OpenEndpoints.each (H : OpenEndpoints p) (hp : Pole.Positive p)
    (b t : ℕ) (x : Offset) : (Pole.blocks p b t).coeff x ≤ 1 := by
  cases b with
  | zero => rw [Pole.block_zero];split <;>simp
  | succ b =>
    by_cases h : t < b+1
    · rw [high_block hp _ _ h]
      simp
    obtain ⟨e⟩ := H t (by omega) x
    have hu := e.all.rooted
    have hs : b ∈ range t := mem_range.mpr (by omega)
    exact (single_le_sum (f := fun i => (Pole.blocks p (i+1) t).coeff x)
      (fun i _ => hp.positive_block _ _ _) hs).trans (hu.symm.le.trans e.bound)

theorem OpenEndpoints.layer (H : OpenEndpoints p) (hp : Pole.Positive p) (hc : Pole.Cone p B)
    (b t : ℕ) : aug (Pole.blocks p b t) ≤ (2*(B:ℝ)*t+1)^2 := by
  have hs : (Pole.blocks p b t).coeff.support ⊆ window B t := fun x hx =>
    by_contra fun ha => Finsupp.mem_support_iff.mp hx (hc.blocks b t x ha)
  rw [aug_eq,← window_card]
  have hk := sum_le_card_nsmul _ _ (1:ℝ)
    (fun x (_ : x ∈ (Pole.blocks p b t).coeff.support) => H.each hp b t x)
  rw [nsmul_eq_mul,mul_one] at hk
  exact hk.trans (by exact_mod_cast card_le_card hs)

theorem OpenEndpoints.total (H : OpenEndpoints p) (hp : Pole.Positive p) (hc : Pole.Cone p B)
    (b N : ℕ) :
    (∑ t ∈ range (N*b+1), aug (Pole.blocks p b t)) ≤
    ((N:ℝ)*b + 1)*(2*(B:ℝ)*(N*b)+1)^2 := by
  have hk := sum_le_card_nsmul (range (N*b+1)) (fun t => aug (Pole.blocks p b t))
    ((2*(B:ℝ)*(N*b)+1)^2) (fun t ht => (H.layer hp hc b t).trans (by
      have h : (t:ℝ) ≤ N*b := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp ht)
      gcongr))
  rw [nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at hk
  exact hk

theorem OpenEndpoints.sublaw (H : OpenEndpoints p) (hp : Pole.Positive p) (hc : Pole.Cone p B) :
    SubLaw p := by
  intro N
  simp_rw [← aug_eq]
  apply no_growth (C := ((N:ℝ)+1)*(2*(B:ℝ)*N+1)^2)
  intro b hb
  apply ((grow hp N b).trans (H.total hp hc b N)).trans
  calc
    _ ≤ ((N:ℝ)*b+b)*(2*(B:ℝ)*(N*b)+b)^2 := by gcongr
    _ = _ := by ring

end IsingCyclic
#print axioms IsingCyclic.high_block
#print axioms IsingCyclic.OpenEndpoints.each
#print axioms IsingCyclic.OpenEndpoints.layer
#print axioms IsingCyclic.OpenEndpoints.total
#print axioms IsingCyclic.OpenEndpoints.sublaw

