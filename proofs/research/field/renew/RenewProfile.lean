import RenewBook

/-! The open profile stops at the beginning of the word.  This supplies
the open atlas without constructing a periodic extension. -/
noncomputable section
open Finset Real IsingBand WindingBand IsingCyclic Filter Topology
open scoped Classical
namespace FieldParity.Local.Renew
variable {p : Pole.Law} {a c m κ h : ℝ}
variable {A : Type} {B : ℕ} (E : Alphabet A B)
namespace Alphabet

def last (w : List A) (j : ℕ) := w.drop (w.length-j)

def value (w : List A) (x : A) : ℕ → ℝ
  | 0 => 0
  | j+1 => E.ψ (last w j) x

def Loss (D a : ℝ) := ∀ (w : List A) x (j : ℕ),
  exp (-D * exp (-(2*a*j))) * E.ψ w x ≤ E.ψ (last w j) x

theorem value_mono (w : List A) (x : A) (j : ℕ) :
    E.value w x j ≤ E.value w x (j+1) := by
  cases j with
  | zero => exact (E.pos _ _).le
  | succ j =>
    simp only [value,last]
    by_cases hj : j < w.length
    · rw [show w.length - j = w.length - (j+1) + 1 by omega,← List.drop_drop]
      cases w.drop (w.length - (j+1)) with
      | nil => exact le_rfl
      | cons _ _ => exact E.mono _ _ _
    rw [Nat.sub_eq_zero_of_le (by omega : w.length ≤ j),
      Nat.sub_eq_zero_of_le (by omega : w.length ≤ j+1)]

theorem read_value (w : List (A × ℕ)) (x : A) (j : ℕ) (hj : j ≤ w.length) :
    IsingCyclic.read Prod.snd E.step w (x,j) =
      E.value (w.map Prod.fst) x (j+1) - E.value (w.map Prod.fst) x j := by
  cases j with
  | zero => simp [IsingCyclic.read,step,value,last,← List.map_drop]
  | succ j =>
    simp only [IsingCyclic.read,step,value,last,Nat.succ_ne_zero,ite_false,
      List.length_map,List.map_drop,List.drop_drop]
    rw [show w.length - (j+1)+1 = w.length-j by omega]

variable {t M : ℕ} {u : Offset}
def Raw (M t : ℕ) (u : Offset) :=
  {w : List A // w.length = M ∧ (w.map E.height).sum = t ∧ (w.map E.shift).sum = u}

instance raw_finite : Fintype (E.Raw M t u) := by
  apply Set.Finite.fintype (s:={w : List A | w.length = M ∧
    (w.map E.height).sum = t ∧ (w.map E.shift).sum = u})
  apply (finite_lists _ (E.finite t) M).subset
  intro w hw
  refine ⟨hw.1.le,fun x hx => ?_⟩
  exact (List.le_sum_of_mem (List.mem_map_of_mem hx)).trans_eq hw.2.1

def atPos (y : E.Raw M t u) (i : Fin M) : A :=
  y.val[i.val]'(by rw [y.property.1]; exact i.isLt)

theorem listed (y : E.Raw M t u) : List.ofFn (E.atPos y) = y.val := by
  apply List.ext_getElem
  · simp [y.property.1]
  intro i hi hi'
  rw [List.getElem_ofFn]
  rfl

def profile (M t : ℕ) (u : Offset) : Profile M (E.Raw M t u) :=
  fun y i => E.value (y.val.take i.val) (E.atPos y i)

theorem profile_valid (M t : ℕ) (u : Offset) : Valid (E.profile M t u) :=
  ⟨fun _ _ => rfl, fun _ _ _ => sub_nonneg.mpr (E.value_mono _ _ _)⟩

theorem profile_suffix {D : ℝ} (hd : 0 ≤ D) (ha : 0 < a) (H : E.Loss D a) :
    Suffix (E.profile M t u) D a := by
  have he (y : E.Raw M t u) (i : Fin M) :
      E.profile M t u y i M = E.ψ (y.val.take i.val) (E.atPos y i) := by
    cases M with
    | zero => exact Fin.elim0 i
    | succ n =>
      simp only [profile,value,last]
      rw [Nat.sub_eq_zero_of_le ((List.length_take_le _ _).trans
        (Nat.le_of_lt_succ i.isLt)),List.drop_zero]
  refine ⟨E.profile_valid _ _ _,?_,hd,ha,?_⟩
  · intro y i; rw [he]; exact E.pos _ _
  intro y i j
  rw [he]
  exact H _ _ _

end Alphabet
end FieldParity.Local.Renew
#print axioms FieldParity.Local.Renew.Alphabet.read_value
#print axioms FieldParity.Local.Renew.Alphabet.profile_suffix
