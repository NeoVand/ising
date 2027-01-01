import SpinPins
open Finset
noncomputable section
namespace Spin

/-! # Slabs with both endpoint layers prescribed -/

variable {T V : Type} [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V]

def both (D : Stack V T) (f : V → Fn T) (u z : ℝ) (x y : Finset T) :=
  ∑ A, wt D.net D.g u z x A * ∏ j ∈ A, (1+u*f j y)

def pushPin (f : V → Fn T) : T ⊕ V → Fn T := Sum.elim (fun _ => 0) f
def pushHt (r : V → ℕ) : T ⊕ V → ℕ := Sum.elim (fun _ => 0) (fun i => r i+1)

theorem both_glue (P : Plane T) (D : Stack V T) (f : V → Fn T) (u z : ℝ)
    (x y : Finset T) :
    both (attachStack P D) (pushPin f) u z x y =
    ∑ A, matrix P u z x A * both D f u z A y := by
  unfold both
  rw [split_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_disjSum,show (attachStack P D).net = attachNet P D from rfl,weight_glue]
  simp [pushPin,matrix,mul_assoc]

omit [Fintype V] in
theorem push_height (P : Plane T) (D : Stack V T) {r : V → ℕ}
    (hr : ∀ i j, j ∈ D.net.adj i → r i ≤ r j + 1) (hf : ∀ i, r (D.layer i) = 0) :
    ∀ i j, j ∈ (attachNet P D).adj i → pushHt r i ≤ pushHt r j + 1 := by
  intro i j
  cases i with
  | inl i => exact fun _ => Nat.zero_le _
  | inr i =>
    cases j with
    | inl j =>
      change Sum.inl j ∈ (incoming D i).disjSum (D.net.adj i) → r i+1 ≤ 0+1
      rw [inl_mem_disjSum]
      intro he
      rw [← (mem_filter.mp he).2,hf]
    | inr j =>
      change Sum.inr j ∈ (incoming D i).disjSum (D.net.adj i) → r i+1 ≤ r j+1+1
      rw [inr_mem_disjSum]
      exact fun h => Nat.succ_le_succ (hr i j h)

theorem two_ends (P : Plane T) (u z : ℝ) (k : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (D : Stack V T)
      (f : V → Fn T) (r : V → ℕ),
      (∀ i, r (D.layer i) = 0) ∧ (∀ i j, j ∈ D.net.adj i → r i ≤ r j + 1) ∧
      (∀ i y, 0 ≤ f i y ∧ f i y ≤ 1) ∧
      (∀ i y, i ∉ y → ∃ j, r j = k ∧ addPin f j y (insert i y)) ∧
      ∀ x y, strip (matrix P u z) (k+2) x y = both D f u z x y * matrix P u z ∅ y := by
  induction k with
  | zero =>
    refine ⟨T,inferInstance,inferInstance,initial P,single,fun _ => 0,fun _ => rfl,
      fun _ _ _ => Nat.zero_le _,?_,?_,?_⟩
    · intro i y
      unfold single hit
      split <;> norm_num
    · intro i y hi
      refine ⟨i,rfl,?_,?_,?_⟩
      · simp [single,hit,hi]
      · simp [single,hit]
      · intro j hj; simp [single,hit,hj]
    · intro x y
      rw [strip,both,sum_mul]
      refine sum_congr rfl fun A _ => ?_
      have h (j : T) : 1+u*single j y = if j ∈ y then (1+u) else 1 := by
        by_cases hj : j ∈ y <;> simp [single, hit,hj]
      have he : strip (matrix P u z) 1 A y = matrix P u z A y := by simp [strip]
      rw [he,weighted_vertical P u z A y, inter_comm y A]
      simp_rw [h]
      rw [← prod_filter, filter_mem_eq_inter, prod_const, mul_assoc]
      rfl
  | succ k ih =>
    obtain ⟨V,fin,dec,D,f,r,hf,hr,hg,ha,he⟩ := ih
    refine ⟨T ⊕ V,inferInstance,inferInstance,attachStack P D,pushPin f,pushHt r,
      fun _ => rfl,push_height P D hr hf,?_,?_,?_⟩
    · rintro (i | i) y
      · exact ⟨le_rfl,zero_le_one⟩
      · exact hg _ _
    · intro i y hi
      obtain ⟨j,hj,h0,h1,hd⟩ := ha i y hi
      refine ⟨Sum.inr j,congrArg Nat.succ hj,h0,h1,?_⟩
      rintro (a|a) hn
      · rfl
      · exact hd a (fun h => hn (congrArg Sum.inr h))
    · intro x y
      rw [strip,both_glue,sum_mul]
      refine sum_congr rfl fun A _ => ?_
      rw [he,mul_assoc]

def endPins (f : V → Fn T) : T ⊕ V → Finset T × Finset T → ℝ
  | .inl i, (x,_) => single i x
  | .inr j, (_,y) => f j y

theorem both_part (P : Plane T) (D : Stack V T) (f : V → Fn T)
    (u z : ℝ) (x y : Finset T) :
    both (attachStack P D) (pushPin f) u z x y =
      part (attachNet P D) (endPins f) u z (x,y) := by
  refine sum_congr rfl fun A _ => ?_
  have hm (i : T ⊕ V) : 1 + u * endPins f i (x,y) =
      (1 + u * (attachStack P D).g i x) * (1 + u * pushPin f i y) := by
    cases i <;> simp [endPins,attachStack,pushPin]
  unfold wt
  simp_rw [hm,prod_mul_distrib]
  rw [mul_assoc]
  rfl

theorem pin_slab (P : Plane T) {p u z : ℝ} (hr : Regime p u z)
    (k : ℕ) (x y : Finset T) (i : T) (hi : i ∉ y) :
    let W := matrix P u z
    |(Real.log (strip W (k+3) x (insert i y)) - Real.log (strip W (k+3) x y)) -
      (Real.log (strip W (k+3) ∅ (insert i y)) - Real.log (strip W (k+3) ∅ y))| ≤
        4*u*(1/2:ℝ)^(k+1) := by
  obtain ⟨V,fin,dec,D,f,r,hf,hr',hg,ha,he⟩ := two_ends P u z k
  let G := attachNet P D
  let g := endPins f
  have hh : ∀ j X, 0 ≤ g j X ∧ g j X ≤ 1 := by
    rintro (a|a) ⟨b,c⟩
    · change 0 ≤ single a b ∧ single a b ≤ 1
      unfold single hit
      split <;> norm_num
    · exact hg _ _
  have h0 := fun j X => (hh j X).1
  have h1 := fun j X => (hh j X).2
  obtain ⟨j,hj,hj0,hj1,hd⟩ := ha i y hi
  have hadd (X) : addPin g (Sum.inr j) (X,y) (X,insert i y) := by
    refine ⟨hj0,hj1,?_⟩
    rintro (a|a) hn
    · rfl
    · exact hd a (fun h => hn (congrArg Sum.inr h))
  have hnear (a) (hs : 0 < pushHt r a) : g a (x,y) = g a (∅,y) := by
    cases a with
    | inl i => exact False.elim (lt_irrefl 0 hs)
    | inr i => rfl
  have hm := pinned_log_cross G hr h0 h1 (hadd x) (hadd ∅) (pushHt r)
    (push_height P D hr' hf) hnear
  have hp := fun X Y => part_pos G h0 hr.interaction.le hr.occupied.le (X,Y)
  have hm' := matrix_pos P hr.interaction.le hr.occupied
  rw [show pushHt r (Sum.inr j) = k+1 from congrArg Nat.succ hj,
    Real.log_div (hp _ _).ne' (hp _ _).ne',Real.log_div (hp _ _).ne' (hp _ _).ne'] at hm
  have hw (X Y) : strip (matrix P u z) (k+3) X Y =
      part G g u z (X,Y) * matrix P u z ∅ Y := by
    rw [strip,←both_part,both_glue,sum_mul]
    refine sum_congr rfl fun A _ => ?_
    rw [he,mul_assoc]
  have hl (X Y) : Real.log (strip (matrix P u z) (k+3) X Y) =
      Real.log (part G g u z (X,Y)) + Real.log (matrix P u z ∅ Y) := by
    rw [hw,Real.log_mul (hp _ _).ne' (hm' _ _).ne']
  dsimp only
  simp_rw [hl]
  refine le_trans (le_of_eq (congrArg abs ?_)) hm
  ring

end Spin

#print axioms Spin.both_glue
#print axioms Spin.push_height
#print axioms Spin.two_ends
#print axioms Spin.both_part
#print axioms Spin.pin_slab
