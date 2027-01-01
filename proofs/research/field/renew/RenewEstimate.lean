import RenewPhysical
import RenewHeight
import RenewNormalize

/-! Inputs for the two remaining estimates involve only physical words
and singleton cuts. The block law does not occur in them. -/
noncomputable section
open Finset Real IsingBand WindingBand IsingCyclic Filter Topology
open scoped Classical
namespace FieldParity.Local.Renew
variable {p : Pole.Law} {a c m κ h : ℝ}
open IsingWind.Flat TilePressure
variable {A : Type} {B : ℕ} (E : Alphabet A B)
namespace Alphabet
namespace Physical
variable {E} (P : E.Physical κ h m) {t : ℕ} {u : Offset}

def piece (t : ℕ) (u : Offset) (i : Span t) :=
  ∑ y : E.Raw i.val t u, E.F P.encode κ h m y.val

def whole (t : ℕ) :=
  if t = 0 then 1 else ∑ u ∈ window B t, ∑ i : Span t, P.piece t u i

def Few (ν σ K : ℝ) := ∀ t, 0 < t → ∀ u,
  (∑ i : Span t, if (i.val:ℝ) < ν*t then P.piece t u i else 0) ≤ K * rate σ t

def Ends (c D : ℝ) := ∀ n : ℕ, C h (cubicK κ) (n • axis 0) 0 * exp (m*n) ≤
  D * (rate c n + conv (rate c) (conv P.whole (rate c)) n)

theorem open_eq (i : Span t) : openBatch (E.batch t u i) = P.piece t u i := by
  change (∑ y : E.Raw i.val t u, openWord (E.profile i.val t u) y) = _
  exact sum_congr rfl fun y _ => P.telescopes y

theorem all_blocks (ht : 0 < t) (u : Offset) :
    (∑ i : Span t, P.piece t u i) =
      ∑ b ∈ range t, (Pole.blocks E.law (b+1) t).coeff u := by
  simp_rw [← P.open_eq]
  exact (E.atlas ht u).rooted

theorem whole_eq : P.whole = words E.law := by
  funext t
  by_cases ht : t = 0
  · subst t
    simp [whole,words,total,Pole.blocks]
  rw [whole,ite_eq_right ht,words,sum_range_succ']
  simp_rw [P.all_blocks (Nat.pos_of_ne_zero ht)]
  rw [sum_comm]
  have hz : total E.law 0 t = 0 := by simp [total,Pole.blocks,ht]
  rw [hz,add_zero]
  refine sum_congr rfl fun b _ => ?_
  rw [total,aug_eq]
  symm
  apply sum_subset
  · exact fun u hu => by_contra fun hn =>
      Finsupp.mem_support_iff.mp hu (E.supported.blocks _ _ _ hn)
  exact fun _ _ hu => Finsupp.notMem_support_iff.mp hu

theorem probability {D ν σ K L : ℝ} (hk : 0 < κ) (hh : 0 ≤ h)
    (hm : m = lengthRate hk hh (axis 0))
    (hd : 0 ≤ D) (ha : 0 < a) (loss : E.Loss D a)
    (hν : 0 < ν) (hσ : 0 < σ) (hK : 0 ≤ K) (few : P.Few ν σ K)
    (hc : 0 < c) (ends : P.Ends c L) :
    HasSum (Pole.massAt E.law) 1 ∧ ∃ b : ℝ, 0 < b ∧ Pole.Moment E.law b := by
  subst m
  let O := fun t (ht : 0 < t) u => P.endpoint hk hh rfl ht u
  have hD : ∀ t ht u i, Suffix ((O t ht u).G i).P D a :=
    fun _ _ _ _ => E.profile_suffix hd ha loss
  have hS : ∀ t ht u, Short (O t ht u) ν σ K := by
    intro t ht u
    have hu := few t ht u
    simp_rw [← P.open_eq] at hu
    exact hu
  have H : OpenEndpoints E.law := fun t ht u => ⟨O t ht u⟩
  obtain ⟨b,hb,hb'⟩ := moment_from_words E.positive E.supported ha hν hσ hK O hD hS
  unfold Ends at ends
  rw [P.whole_eq] at ends
  exact ⟨normalize hk hh E.positive (H.sublaw E.positive E.supported) hb hb' hc ends,
    b,hb,hb'⟩

end Physical
end Alphabet
end FieldParity.Local.Renew
#print axioms FieldParity.Local.Renew.Alphabet.Physical.all_blocks
#print axioms FieldParity.Local.Renew.Alphabet.Physical.whole_eq
#print axioms FieldParity.Local.Renew.Alphabet.Physical.probability
