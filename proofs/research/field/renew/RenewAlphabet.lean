import RenewSeries
import Mathlib.Data.Set.Finite.List

/-! Raw letters and their positive conditional weights. A link length
is a decoration; it is not part of the supplied physical alphabet. -/
noncomputable section
open Finset Real IsingBand WindingBand IsingCyclic Filter Topology
open scoped Classical
namespace FieldParity.Local.Renew
variable {p : Pole.Law} {a c m κ h : ℝ}

structure Alphabet (A : Type) (B : ℕ) where
  height : A → ℕ
  shift : A → Offset
  advance : ∀ x, 0 < height x
  cone : ∀ x, shift x ∈ window B (height x)
  finite : ∀ n, {x | height x ≤ n}.Finite
  ψ : List A → A → ℝ
  pos : ∀ w x, 0 < ψ w x
  mono : ∀ y w x, ψ w x ≤ ψ (y::w) x

variable {A : Type} {B : ℕ} (E : Alphabet A B)
namespace Alphabet

def step (w : List (A × ℕ)) (x : A × ℕ) :=
  if x.2 = 0 then E.ψ [] x.1 else
    E.ψ (w.map Prod.fst) x.1 - E.ψ ((w.map Prod.fst).drop 1) x.1

theorem step_nonneg (w : List (A × ℕ)) (x : A × ℕ) : 0 ≤ E.step w x := by
  unfold step
  split
  · exact (E.pos _ _).le
  apply sub_nonneg.mpr
  cases w.map Prod.fst with
  | nil => exact le_rfl
  | cons y w => exact E.mono _ _ _

theorem length_le {X : Type} (H : X → ℕ) (hH : ∀ x, 0 < H x) (w : List X) :
    w.length ≤ (w.map H).sum := by
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    have := hH x
    omega

theorem finite_lists {X : Type} (s : Set X) (hs : s.Finite) (n : ℕ) :
    {w : List X | w.length ≤ n ∧ ∀ x ∈ w, x ∈ s}.Finite := by
  let _ : Finite s := hs
  apply ((List.finite_length_le s n).image (List.map Subtype.val)).subset
  intro w hw
  exact ⟨w.attachWith (· ∈ s) hw.2,by simpa using hw.1,by simp⟩

def ht (x : A × ℕ) := E.height x.1
def disp (x : A × ℕ) := E.shift x.1

theorem shift_mem (w : List (A × ℕ)) :
    (w.map E.disp).sum ∈ window B (w.map E.ht).sum := by
  induction w with
  | nil => simp [window]; rfl
  | cons x w ih =>
    simp only [List.map_cons,List.sum_cons]
    apply Pole.window_add (j:=E.ht x) (Nat.le_add_right _ _) (E.cone x.1)
    simpa [disp] using ih

def admissible (b t : ℕ) (x : Offset) (w : List (A × ℕ)) :=
  Fits Prod.snd w ∧ num Prod.snd w = b ∧
    (w.map E.ht).sum = t ∧ (w.map E.disp).sum = x ∧ 0 < mass Prod.snd E.step w

theorem finite_admissible (b t : ℕ) (x : Offset) :
    {w | E.admissible b t x w}.Finite := by
  apply (finite_lists _ ((E.finite t).prod (Set.finite_Iic t)) t).subset
  intro w hw
  obtain ⟨h,_,he,_,_⟩ := hw
  have hl := (length_le E.ht (fun z => E.advance z.1) w).trans_eq he
  refine ⟨hl,?_⟩
  intro z hz
  have hm : E.ht z ≤ t := (List.le_sum_of_mem (List.mem_map_of_mem hz)).trans_eq he
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hz
  exact ⟨hm,(h i hi).trans (hi.le.trans hl)⟩

def entries (b t : ℕ) (x : Offset) := (E.finite_admissible b t x).toFinset

theorem entries_mem {b t : ℕ} {x : Offset} {w : List (A × ℕ)} :
    w ∈ E.entries b t x ↔ E.admissible b t x w := Set.Finite.mem_toFinset _

end Alphabet
end FieldParity.Local.Renew
#print axioms FieldParity.Local.Renew.Alphabet.finite_admissible
