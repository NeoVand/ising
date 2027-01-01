import ShiftCoefficient

/-! Removing a distinguished letter by averaging over the M physical shifts.
The shift permutations may have fixed points. -/
noncomputable section
open Finset
open scoped Classical
namespace IsingCyclic
variable {M : ℕ} [NeZero M] {α : Type} [Fintype α]

def mark (C : α → Finset (Fin M)) (W : α → ℝ) (i : Fin M) (x : α) :=
  if i ∈ C x then W x / (C x).card else 0

def miss (C : α → Finset (Fin M)) (W : α → ℝ) (x : α) :=
  if C x = ∅ then W x else 0

omit [NeZero M] [Fintype α] in
theorem all_marks (C : α → Finset (Fin M)) (W : α → ℝ) (x : α) :
    (∑ i, mark C W i x) + miss C W x = W x := by
  unfold mark miss
  by_cases h : C x = ∅
  · simp [h]
  have h0 : (0 : ℝ) < (C x).card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  rw [← sum_filter,show univ.filter (fun i => i ∈ C x) = C x by ext; simp,
    sum_const, nsmul_eq_mul, ite_eq_right h, add_zero]
  field_simp

theorem unroot (C : α → Finset (Fin M)) (W : α → ℝ) (S : Fin M → Equiv.Perm α)
    (hW : ∀ i x, W (S i x) = W x)
    (hC : ∀ i x j, j ∈ C (S i x) ↔ i + j ∈ C x) :
    (∑ x, W x) / (M:ℝ) =
    (∑ x, mark C W 0 x) + (∑ x, miss C W x) / (M:ℝ) := by
  have hmarks (i : Fin M) : ∑ x, mark C W i x = ∑ x, mark C W 0 x := by
    refine Fintype.sum_equiv (S i) _ _ fun x => ?_
    have hc : (C (S i x)).card = (C x).card :=
      card_equiv (Equiv.addLeft i) (hC i x)
    simp only [mark,hC,add_zero,hc,hW]
  have he : ∑ x, W x = ((M:ℝ) * ∑ x, mark C W 0 x) + ∑ x, miss C W x := by
    calc
      ∑ x, W x = ∑ x, ((∑ i, mark C W i x) + miss C W x) :=
        sum_congr rfl fun x _ => (all_marks C W x).symm
      _ = _ := by
        rw [sum_add_distrib, sum_comm]
        simp only [hmarks,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [he,add_div,mul_div_cancel_left₀ _ hm]

abbrev Links (M : ℕ) := Fin M → Fin M

def rot {β : Type} (t : Fin M) : Equiv.Perm (Fin M → β) where
  toFun x i := x (t+i)
  invFun x i := x (-t+i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

def cuts (x : Links M) :=
  univ.filter fun j => ∀ i : Fin M, (x (j+i)).val ≤ i.val

theorem cuts_rot (t : Fin M) (x : Links M) (j : Fin M) :
    j ∈ cuts (rot t x) ↔ t+j ∈ cuts x := by
  simp [cuts,rot,add_assoc]

def linear (x : Links M) := ∀ i, x i ≤ i

theorem cut_zero (x : Links M) : 0 ∈ cuts x ↔ linear x := by
  simp [cuts,linear]

theorem cut_pos {x : Links M} (hx : linear x) : 0 < (cuts x).card :=
  card_pos.mpr ⟨0,(cut_zero _).mpr hx⟩

/-- In a linear presentation a cut is free precisely when no later
letter reads a part of the word strictly to the left of that cut. -/
theorem cut_iff (x : Links M) (hx : linear x) (j : Fin M) :
    j ∈ cuts x ↔ ∀ k : Fin M, j ≤ k → (x k).val + j.val ≤ k.val := by
  simp only [cuts,mem_filter,mem_univ,true_and]
  constructor
  · intro h k hk
    have h' := h (k-j)
    rw [add_sub_cancel,Fin.sub_val_of_le hk] at h'
    omega
  · intro h i
    by_cases hlt : j.val + i.val < M
    · have he := Fin.val_add_eq_of_add_lt hlt
      have h' := h (j+i) (by omega)
      omega
    · have h' := hx (j+i)
      have he := Fin.val_add j i
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at he
      omega

end IsingCyclic
#print axioms IsingCyclic.all_marks
#print axioms IsingCyclic.unroot
#print axioms IsingCyclic.cuts_rot
#print axioms IsingCyclic.cut_zero
#print axioms IsingCyclic.cut_pos
#print axioms IsingCyclic.cut_iff
