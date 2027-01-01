import CyclicRoot

/-! Exact product expansions for a finite rotation-invariant family of
decorated words. Cumulative memory F at k+1 is the weight with the final
k letters read, with F at 0 set to zero. -/
noncomputable section
open Finset
open scoped Classical
namespace IsingCyclic

variable {M : ℕ} [NeZero M] {X : Type}
abbrev Profile (M : ℕ) (X : Type) := X → Fin M → ℕ → ℝ

def delta (P : Profile M X) (x : X) (i j : Fin M) :=
  P x i (j.val+1) - P x i j.val

def term (P : Profile M X) (x : X) (s : Links M) := ∏ i, delta P x i (s i)
def whole (P : Profile M X) (x : X) := ∏ i, P x i M
def openWord (P : Profile M X) (x : X) := ∏ i, P x i (i.val+1)

def Valid (P : Profile M X) : Prop :=
  (∀ x i, P x i 0 = 0) ∧ (∀ x i j, 0 ≤ delta P x i j)

variable {P : Profile M X}

omit [NeZero M] in
theorem Valid.nonneg (H : Valid P) (x : X) (s : Links M) : 0 ≤ term P x s :=
  prod_nonneg (fun i _ => H.2 x i _)

omit [NeZero M] in
theorem Valid.total (H : Valid P) (x : X) (i : Fin M) :
    ∑ j, delta P x i j = P x i M := by
  unfold delta
  rw [Fin.sum_univ_eq_sum_range (fun j => P x i (j+1) - P x i j),
    sum_range_sub,H.1,sub_zero]

omit [NeZero M] in
theorem Valid.initial (H : Valid P) (x : X) (i : Fin M) :
    ∑ j, (if j ≤ i then delta P x i j else 0) = P x i (i.val+1) := by
  rw [← sum_filter]
  have he : (∑ j ∈ univ.filter (fun j : Fin M => j ≤ i), delta P x i j) =
      ∑ j ∈ range (i.val+1), (P x i (j+1) - P x i j) := by
    refine sum_bij (fun j _ => j.val) (fun j hj => ?_) (fun _ _ _ _ h => Fin.ext h)
      (fun j hj => ?_) (fun _ _ => rfl)
    · have hj' := (mem_filter.mp hj).2
      exact mem_range.mpr (by omega)
    · have hj' := mem_range.mp hj
      exact ⟨⟨j,by omega⟩,mem_filter.mpr ⟨mem_univ _,by change j ≤ i.val;omega⟩, rfl⟩
  rw [he,sum_range_sub,H.1,sub_zero]

omit [NeZero M] in
theorem Valid.product (H : Valid P) (x : X) :
    ∑ s, term P x s = whole P x := by
  unfold term whole
  rw [← Fintype.prod_sum (delta P x)]
  exact prod_congr rfl (fun i _ => H.total x i)

omit [NeZero M] in
theorem Valid.line (H : Valid P) (x : X) :
    ∑ s, (if linear s then term P x s else 0) = openWord P x := by
  have aux (s : Links M) :
      (if linear s then term P x s else 0) = ∏ i, if s i ≤ i then delta P x i (s i) else 0 := by
    by_cases h : linear s
    · rw [ite_eq_left h]
      exact prod_congr rfl (fun i _ => (ite_eq_left (h i)).symm)
    · rw [ite_eq_right h]
      unfold linear at h
      push Not at h
      obtain ⟨j,hj⟩ := h
      exact (prod_eq_zero (mem_univ j) (ite_eq_right (not_le.mpr hj))).symm
  simp_rw [aux]
  rw [← Fintype.prod_sum (fun i j => if j ≤ i then delta P x i j else 0)]
  exact prod_congr rfl (fun i _ => H.initial x i)


structure Rotation (P : Profile M X) where
  map : Fin M → Equiv.Perm X
  agrees : ∀ t x i (k : ℕ), k ≤ M → P (map t x) i k = P x (t+i) k

theorem Rotation.preserves (S : Rotation P) (t : Fin M) (x : X) (s : Links M) :
    term P (S.map t x) (rot t s) = term P x s := by
  refine Fintype.prod_equiv (Equiv.addLeft t) _ _ fun i => ?_
  change delta P (S.map t x) i (s (t+i)) = delta P x (t+i) (s (t+i))
  unfold delta
  rw [S.agrees _ _ _ _ (by omega), S.agrees _ _ _ _ (by omega)]

variable [Fintype X]

def linearSum (P : Profile M X) :=
  ∑ x, ∑ s, if linear s then term P x s / (cuts s).card else 0

def failure (P : Profile M X) :=
  ∑ x, ∑ s, if cuts s = ∅ then term P x s else 0

theorem rotation_identity (H : Valid P) (S : Rotation P) :
    (∑ x, whole P x) / (M:ℝ) = linearSum P + failure P / (M:ℝ) := by
  let W : X × Links M → ℝ := fun z => term P z.1 z.2
  let C : X × Links M → Finset (Fin M) := fun z => cuts z.2
  let R : Fin M → Equiv.Perm (X × Links M) := fun t => (S.map t).prodCongr (rot t)
  have h := unroot C W R (fun t z => S.preserves t z.1 z.2) (fun t z => cuts_rot t z.2)
  simp only [Fintype.sum_prod_type,mark,C,W,miss,cut_zero,H.product] at h
  exact h

omit [Fintype X] in
theorem dominate (H : Valid P) (x : X) :
    0 ≤ (∑ s, if linear s then term P x s / (cuts s).card else 0) ∧
    (∑ s, if linear s then term P x s / (cuts s).card else 0) ≤ openWord P x := by
  constructor
  · exact sum_nonneg fun s _ => ite_nonneg (div_nonneg (H.nonneg _ _) (by positivity)) le_rfl
  · rw [← H.line]
    apply sum_le_sum
    intro s _
    split
    · rename_i hs
      exact div_le_self (H.nonneg x s) (by exact_mod_cast cut_pos hs)
    · exact le_rfl

end IsingCyclic
#print axioms IsingCyclic.Valid.nonneg
#print axioms IsingCyclic.Valid.total
#print axioms IsingCyclic.Valid.initial
#print axioms IsingCyclic.Valid.product
#print axioms IsingCyclic.Valid.line
#print axioms IsingCyclic.Rotation.preserves
#print axioms IsingCyclic.rotation_identity
#print axioms IsingCyclic.dominate
