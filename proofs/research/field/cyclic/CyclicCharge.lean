import CyclicParse

/-! Contributions read only the last L x letters, so a free cut
separates all factors, even though their weights use variable memory. -/
noncomputable section
namespace IsingCyclic
open Finset
open scoped Classical

variable {A : Type} {L : A → ℕ} {f : List A → A → ℝ}

def read (L : A → ℕ) (f : List A → A → ℝ) (h : List A) (x : A) :=
  f (h.drop (h.length - L x)) x

def run (L : A → ℕ) (f : List A → A → ℝ) : List A → List A → ℝ
  | _, [] => 1
  | h, x::w => read L f h x * run L f (h++[x]) w

def mass (L : A → ℕ) (f : List A → A → ℝ) := run L f []

theorem run_append (L : A → ℕ) (f : List A → A → ℝ) (h u v : List A) :
    run L f h (u++v) = run L f h u * run L f (h++u) v := by
  induction u generalizing h with
  | nil => simp [run]
  | cons x u ih => simp [run,ih,List.append_assoc,mul_assoc]

theorem run_past {v : List A} (p h : List A)
    (hv : ∀ i (hi : i < v.length), L v[i] ≤ h.length+i) :
    run L f (p++h) v = run L f h v := by
  induction v generalizing h with
  | nil => rfl
  | cons x v ih =>
    have hx : L x ≤ h.length := by exact hv 0 (by simp)
    have hh : read L f (p++h) x = read L f h x := by
      unfold read
      rw [List.length_append,show p.length+h.length-L x = p.length+(h.length-L x) by omega,
        ← List.drop_drop,List.drop_append_length]
    rw [run,run,hh,List.append_assoc,ih]
    intro i hi
    have h' := hv (i+1) (by simp [hi])
    simp only [List.getElem_cons_succ] at h'
    simp only [List.length_append,List.length_singleton]
    omega

theorem mass_append {v : List A} (hv : Fits L v) (f : List A → A → ℝ) (u : List A) :
    mass L f (u++v) = mass L f u * mass L f v := by
  have h := run_past (L := L) (f := f) (v := v) u [] (by simpa [Fits] using hv)
  rw [List.append_nil] at h
  unfold mass
  rw [run_append,List.nil_append,h]

theorem mass_nonneg (L : A → ℕ) (hf : ∀ h x, 0 ≤ f h x) (w : List A) :
    0 ≤ mass L f w := by
  suffices ∀ h, 0 ≤ run L f h w from this []
  induction w with
  | nil => simp [run]
  | cons x w ih =>
    intro h
    rw [run]
    exact mul_nonneg (hf _ _) (ih _)

theorem run_ofFn (L : A → ℕ) (f : List A → A → ℝ) {M : ℕ}
    (l : Fin M → A) (h : List A) : run L f h (List.ofFn l) =
    ∏ i, read L f (h ++ (List.ofFn l).take i.val) (l i) := by
  induction M generalizing h with
  | zero => simp [run]
  | succ M ih =>
    rw [Fin.prod_univ_succ,List.ofFn_succ,run,ih]
    simp

theorem mass_ofFn {M : ℕ} {X : Type} {P : Profile M X} (x : X) (s : Links M)
    (l : Fin M → A) (h : ∀ i, read L f ((List.ofFn l).take i.val) (l i) =
      delta P x i (s i)) :
    mass L f (List.ofFn l) = term P x s := by
  unfold mass term
  rw [run_ofFn]
  exact prod_congr rfl fun i _ => h i

end IsingCyclic
#print axioms IsingCyclic.run_append
#print axioms IsingCyclic.run_past
#print axioms IsingCyclic.mass_append
#print axioms IsingCyclic.mass_nonneg
#print axioms IsingCyclic.run_ofFn
#print axioms IsingCyclic.mass_ofFn

