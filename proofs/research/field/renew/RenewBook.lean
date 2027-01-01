import RenewAlphabet

/-! The one-block law is a finite sum over all linked decorated words;
no probability or convolution identity enters its definition. -/
noncomputable section
open Finset Real IsingBand WindingBand IsingCyclic Filter Topology
open scoped Classical
namespace FieldParity.Local.Renew
variable {p : Pole.Law} {a c m κ h : ℝ}
variable {A : Type} {B : ℕ} (E : Alphabet A B)
namespace Alphabet

def law : Pole.Law := fun t =>
  ∑ x ∈ window B t, AddMonoidAlgebra.single x
    (∑ w ∈ E.entries 1 t x, mass Prod.snd E.step w)

theorem entry_window {u t b} {w : List (A × ℕ)} (hw : w ∈ E.entries b t u) :
    u ∈ window B t := by
  obtain ⟨_,_,rfl,rfl,_⟩ := E.entries_mem.mp hw
  exact E.shift_mem w

theorem coeff (t : ℕ) (u : Offset) : (E.law t).coeff u =
    ∑ w ∈ E.entries 1 t u, mass Prod.snd E.step w := by
  rw [law,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  by_cases hu : u ∈ window B t
  · simp [Finsupp.single_apply,hu]
  · have he : E.entries 1 t u = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hw => hu (E.entry_window hw)
    simp [Finsupp.single_apply,hu,he]

def book : Book (A × ℕ) E.law where
  L := Prod.snd
  f := E.step
  height := E.ht
  shift := E.disp
  nonneg := E.step_nonneg
  advance x := E.advance x.1
  words := E.entries
  mem := E.entries_mem
  law := E.coeff

theorem positive : Pole.Positive E.law := by
  constructor
  · intro j u
    rw [E.coeff]
    exact sum_nonneg fun _ _ => mass_nonneg _ E.step_nonneg _
  ext u
  rw [E.coeff]
  have he : E.entries 1 0 u = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨_,hn,ht,_,_⟩ := E.entries_mem.mp hw
    have hl := (length_le E.ht (fun z => E.advance z.1) w).trans_eq ht
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)] at hn
    simp [num] at hn
  simp [he]

theorem supported : Pole.Cone E.law B := by
  intro j u hu
  rw [E.coeff] at hu
  obtain ⟨w,hw,_⟩ := exists_ne_zero_of_sum_ne_zero hu
  exact E.entry_window hw

theorem atom (x : A) : 0 < Pole.massAt E.law (E.height x,E.shift x) := by
  change 0 < (E.law (E.height x)).coeff (E.shift x)
  rw [E.coeff]
  apply sum_pos (fun _ hw => (E.entries_mem.mp hw).2.2.2.2)
  have hf : Fits Prod.snd [(x,0)] := by
    intro i hi
    simp at hi
    obtain rfl : i = 0 := by omega
    exact le_rfl
  refine ⟨[(x,0)], E.entries_mem.mpr ⟨hf,?_,?_,?_,?_⟩⟩
  · rw [num_cons,ite_eq_left hf]; simp [num]
  · simp [ht]
  · simp [disp]
  · simpa [mass,run,IsingCyclic.read,step] using E.pos [] x

end Alphabet
end FieldParity.Local.Renew
#print axioms FieldParity.Local.Renew.Alphabet.book
#print axioms FieldParity.Local.Renew.Alphabet.positive
#print axioms FieldParity.Local.Renew.Alphabet.supported
#print axioms FieldParity.Local.Renew.Alphabet.atom
