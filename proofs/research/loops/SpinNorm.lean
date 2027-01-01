import SpinGas
open Finset
noncomputable section
namespace Spin

/-! # The uncentered weighted coefficient norm on boundary functions

The independent reference probability will enter the projection. The
basis itself is independent of temperature and field. -/

variable {T : Type} [DecidableEq T]

abbrev Fn (T : Type) := Finset T → ℝ

def coef (f : Fn T) (A : Finset T) : ℝ :=
  f A - ∑ B ∈ (A.powerset.erase A).attach, coef f B.1
termination_by A.card
decreasing_by
  classical
  exact card_lt_card ((ssubset_iff_subset_ne).mpr
    ⟨mem_powerset.mp (mem_erase.mp B.2).2, (mem_erase.mp B.2).1⟩)

theorem coef_rec (f : Fn T) (A : Finset T) :
    coef f A = f A - ∑ B ∈ A.powerset.erase A, coef f B := by
  rw [coef, ← sum_attach (A.powerset.erase A) (coef f)]

theorem expand (f : Fn T) (A : Finset T) :
    (∑ B ∈ A.powerset, coef f B) = f A := by
  rw [← sum_erase_add _ _ (mem_powerset.mpr (Subset.refl A)), coef_rec f A]
  ring

theorem unique (f c : Fn T) (h : ∀ A, (∑ B ∈ A.powerset, c B) = f A) :
    coef f = c := by
  funext A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have hs : (∑ B ∈ A.powerset.erase A, coef f B) =
        ∑ B ∈ A.powerset.erase A, c B :=
      sum_congr rfl fun B hb => ih B ((ssubset_iff_subset_ne).mpr
        ⟨mem_powerset.mp (mem_erase.mp hb).2, (mem_erase.mp hb).1⟩)
    have hh := h A
    rw [← sum_erase_add _ _ (mem_powerset.mpr (Subset.refl A))] at hh
    rw [coef_rec, hs]
    linarith

theorem coef_add (f g : Fn T) : coef (f+g) = coef f + coef g :=
  unique _ _ fun A => by simp only [Pi.add_apply, sum_add_distrib, expand]

theorem coef_sub (f g : Fn T) : coef (f-g) = coef f - coef g :=
  unique _ _ fun A => by simp only [Pi.sub_apply, sum_sub_distrib, expand]

theorem coef_smul (a : ℝ) (f : Fn T) : coef (a • f) = a • coef f :=
  unique _ _ fun A => by simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, expand]

theorem coef_hit (A : Finset T) :
    coef (hit A) = fun B => if A = B then 1 else 0 :=
  unique _ _ fun S => by simp [hit]

theorem coef_const (a : ℝ) :
    coef (fun _ : Finset T => a) = fun B => if ∅ = B then a else 0 :=
  unique _ _ fun S => by simp

def cost (A : Finset T) : ℝ := 4 ^ A.card

omit [DecidableEq T] in
theorem cost_pos (A : Finset T) : 0 < cost A := by unfold cost; positivity

omit [DecidableEq T] in
theorem cost_one (A : Finset T) : 1 ≤ cost A := one_le_pow₀ (by norm_num)

theorem cost_insert {A : Finset T} {i : T} (hi : i ∉ A) :
    cost (insert i A) = 4*cost A := by
  unfold cost
  rw [card_insert_of_notMem hi, pow_succ']

theorem cost_insert_le (A : Finset T) (i : T) :
    cost (insert i A) ≤ 4*cost A := by
  unfold cost
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (card_insert_le _ _)

theorem cost_union (A B : Finset T) :
    cost (A ∪ B) ≤ cost A * cost B := by
  unfold cost
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (card_union_le _ _)

variable [Fintype T]

def size (f : Fn T) := ∑ A, |coef f A| * cost A

theorem size_nonneg (f : Fn T) : 0 ≤ size f :=
  sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (cost_pos _).le

theorem size_add (f g : Fn T) : size (f+g) ≤ size f + size g := by
  unfold size
  rw [coef_add, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Pi.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (cost_pos _).le

theorem size_sub (f g : Fn T) : size (f-g) ≤ size f + size g := by
  unfold size
  rw [coef_sub, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Pi.sub_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub _ _) (cost_pos _).le

theorem size_smul (a : ℝ) (f : Fn T) : size (a • f) = |a| * size f := by
  unfold size
  simp only [coef_smul, Pi.smul_apply, smul_eq_mul, abs_mul, mul_sum, mul_assoc]

theorem size_const (a : ℝ) : size (fun _ : Finset T => a) = |a| := by
  simp [size, coef_const, apply_ite abs, ite_mul, cost]

theorem size_zero : size (0 : Fn T) = 0 := by
  change size (fun _ : Finset T => (0:ℝ)) = 0
  rw [size_const, abs_zero]

theorem size_hit (A : Finset T) : size (hit A) = cost A := by
  simp [size, coef_hit, apply_ite abs, ite_mul]

theorem size_sum {ι : Type*} (I : Finset ι) (f : ι → Fn T) :
    size (∑ i ∈ I, f i) ≤ ∑ i ∈ I, size (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [size_zero]
  | @insert i I hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (size_add _ _).trans (add_le_add_right ih _)

theorem synthesize (f : Fn T) : (∑ A, coef f A • hit A) = f := by
  funext S
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, hit, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  have he : (univ.filter (fun A : Finset T => A ⊆ S)) = S.powerset := by ext; simp
  rw [he, expand]

theorem size_mul_bit (i : T) (f : Fn T) :
    size (hit {i} * f) ≤ 4 * size f := by
  have ht : hit {i} * f = ∑ A, coef f A • hit (insert i A) := by
    calc
      _ = hit {i} * ∑ A, coef f A • hit A := by rw [synthesize]
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun A _ => ?_
        funext S
        have h := hit_pair ({i} : Finset T) A S
        rw [singleton_union] at h
        simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, h]
        ring
  rw [ht]
  refine (size_sum _ _).trans ?_
  unfold size
  rw [mul_sum]
  refine sum_le_sum fun A _ => ?_
  change size ((coef f A) • hit (insert i A)) ≤ _
  rw [size_smul, size_hit, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (cost_insert_le _ _) (abs_nonneg _)

theorem size_evaluate (f : Fn T) (S : Finset T) : |f S| ≤ size f := by
  nth_rw 1 [← expand f S]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h : (∑ A ∈ S.powerset, |coef f A|) ≤ ∑ A, |coef f A| :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
  exact h.trans (sum_le_sum fun A _ => le_mul_of_one_le_right (abs_nonneg _) (cost_one _))

theorem size_center (f : Fn T) (x : Finset T) :
    size (f - fun _ => f x) ≤ 2 * size f := by
  refine (size_sub _ _).trans ?_
  rw [size_const]
  linarith [size_evaluate f x]

end Spin

#print axioms Spin.coef_rec
#print axioms Spin.expand
#print axioms Spin.unique
#print axioms Spin.coef_add
#print axioms Spin.coef_sub
#print axioms Spin.coef_smul
#print axioms Spin.coef_hit
#print axioms Spin.coef_const
#print axioms Spin.cost_pos
#print axioms Spin.cost_one
#print axioms Spin.cost_insert
#print axioms Spin.cost_insert_le
#print axioms Spin.cost_union
#print axioms Spin.size_nonneg
#print axioms Spin.size_add
#print axioms Spin.size_sub
#print axioms Spin.size_smul
#print axioms Spin.size_const
#print axioms Spin.size_zero
#print axioms Spin.size_hit
#print axioms Spin.size_sum
#print axioms Spin.synthesize
#print axioms Spin.size_mul_bit
#print axioms Spin.size_evaluate
#print axioms Spin.size_center
