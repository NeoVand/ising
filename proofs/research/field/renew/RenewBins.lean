import RenewEstimate
import LocalHamiltonian

/-! Remove the fixed transverse endpoint in a two-cap decomposition.
Every raw word, including the empty middle piece, occurs exactly once. -/
noncomputable section
open Finset Real IsingBand WindingBand IsingCyclic Filter Topology
open scoped Classical
namespace FieldParity.Local.Renew
variable {p : Pole.Law} {a c m κ h : ℝ}
open IsingWind.Flat TilePressure
variable {A : Type} {B : ℕ} (E : Alphabet A B)
namespace Alphabet

theorem finite_bin (t : ℕ) : {w : List A | (w.map E.height).sum = t}.Finite := by
  apply (finite_lists _ (E.finite t) t).subset
  intro w hw
  refine ⟨(length_le _ E.advance w).trans_eq hw,fun x hx => ?_⟩
  exact (List.le_sum_of_mem (List.mem_map_of_mem hx)).trans_eq hw

def bin (t : ℕ) := (E.finite_bin t).toFinset

theorem mem_bin {t : ℕ} {w : List A} :
    w ∈ E.bin t ↔ (w.map E.height).sum = t := Set.Finite.mem_toFinset _

theorem offset_mem (w : List A) :
    (w.map E.shift).sum ∈ window B (w.map E.height).sum := by
  induction w with
  | nil => simp [window]; rfl
  | cons x w ih =>
    simp only [List.map_cons,List.sum_cons]
    apply Pole.window_add (j:=E.height x) (Nat.le_add_right _ _) (E.cone x)
    simpa using ih

def key (w : List A) := ((w.map E.shift).sum, w.length)

namespace Physical
variable {E} (P : E.Physical κ h m)

theorem pieces (t : ℕ) (u : Offset) (i : Span t) :
    P.piece t u i = ∑ w ∈ E.bin t with E.key w = (u,i.val), E.F P.encode κ h m w := by
  refine sum_bij (fun y _ => y.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y _
    exact mem_filter.mpr ⟨E.mem_bin.mpr y.property.2.1,
      Prod.ext y.property.2.2 y.property.1⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro w hw
    obtain ⟨ht,he⟩ := mem_filter.mp hw
    exact ⟨⟨w,congrArg Prod.snd he,E.mem_bin.mp ht,congrArg Prod.fst he⟩,mem_univ _,rfl⟩

theorem bin_sum (t : ℕ) :
    (∑ w ∈ E.bin t, E.F P.encode κ h m w) = P.whole t := by
  by_cases ht : t = 0
  · subst t
    have he : E.bin 0 = {[]} := by
      ext w
      rw [E.mem_bin,mem_singleton]
      exact ⟨fun h => List.length_eq_zero_iff.mp
        (Nat.eq_zero_of_le_zero ((length_le _ E.advance w).trans_eq h)),by rintro rfl; rfl⟩
    simp [whole,he,F]
  rw [whole,ite_eq_right ht]
  simp_rw [P.pieces,sum_filter]
  rw [sum_comm (s:=window B t)]
  simp_rw [sum_comm (s:=window B t)]
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun w hw => ?_
  have he := E.mem_bin.mp hw
  have hu := (E.offset_mem w)
  rw [he] at hu
  have hl := (length_le _ E.advance w).trans_eq he
  have hn : 1 ≤ w.length := by
    cases w with
    | nil => simp at he; exact False.elim (ht he.symm)
    | cons _ _ => simp
  let i : Span t := ⟨w.length,mem_Icc.mpr ⟨hn,hl⟩⟩
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp [key,i,hu]
  intro j _ hj
  have hne : w.length ≠ j.val := fun h => hj (Subtype.ext h.symm)
  simp [key,hne]

theorem F_nonneg (hk : 0 ≤ κ) (hh : 0 ≤ h) (w : List A) :
    0 ≤ E.F P.encode κ h m w := by
  unfold F
  split
  · exact zero_le_one
  exact mul_nonneg ((P.encode w).pos_weight hk hh) (exp_pos _).le

end Physical
end Alphabet
end FieldParity.Local.Renew
#print axioms FieldParity.Local.Renew.Alphabet.Physical.bin_sum
