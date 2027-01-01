import SpinSector
open Finset IsingBand Real
noncomputable section
namespace Spin

/-! # Exact Ising normalization

Put the whole in-plane weight on the upper layer. The matrix then differs
from the down-spin gas by a scalar and a diagonal similarity. -/

theorem square_degree (n : ℕ) [NeZero n] (hn : 3 ≤ n) (i : Mom n) :
    ((square n).adj i).card = 4 := by
  have hv : (1 : Fin n).val = 1 := by
    change ((1:ℕ) % n) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have ho : (1:Fin n) ≠ 0 := by intro h; rw [h, Fin.val_zero] at hv; omega
  have ht : (1:Fin n) ≠ -1 := by
    intro h
    have he := congrArg Fin.val h
    rw [Fin.val_neg, ite_eq_right ho, hv] at he
    omega
  let a := ((1,0) : Mom n)
  let b := ((0,1) : Mom n)
  have no : i ∉ ({i+a, i-a, i+b, i-b} : Finset (Mom n)) := by
    simp [sub_eq_add_neg, a, b, ho]
  have h₁ : i+a ∉ ({i-a,i+b,i-b} : Finset (Mom n)) := by
    simp [sub_eq_add_neg, a, b, ho, ht]
  have h₂ : i-a ∉ ({i+b,i-b} : Finset (Mom n)) := by
    simp [sub_eq_add_neg, a, b, ho]
  have h₃ : i+b ∉ ({i-b} : Finset (Mom n)) := by
    simp [sub_eq_add_neg, b, ht]
  change #(({i+a,i-a,i+b,i-b} : Finset (Mom n)).erase i) = 4
  rw [erase_eq_of_notMem no, card_insert_of_notMem h₁, card_insert_of_notMem h₂,
    card_insert_of_notMem h₃, card_singleton]

variable {T : Type} [DecidableEq T]

def down (X : Finset T) (i : T) : ℝ := if i ∈ X then 1 else 0
def spin (X : Finset T) (i : T) : ℝ := 1-2*down X i

theorem twice_edges (G : Net T) (X : Finset T) :
    ∑ i ∈ X, #(G.adj i ∩ X) = 2 * edges G X := by
  induction X using Finset.induction_on with
  | empty => simp [edges]
  | @insert i X hi ih =>
    have h (j : T) : #(G.adj j ∩ insert i X) =
        #(G.adj j ∩ X) + if j ∈ G.adj i then 1 else 0 := by
      by_cases hc : j ∈ G.adj i
      · have h' : G.adj j ∩ insert i X = insert i (G.adj j ∩ X) := by
          ext k
          by_cases he : k = i
          · simp [he, (G.symm i j).mpr hc]
          · simp [he]
        rw [h', card_insert_of_notMem (by simp [hi]), ite_eq_left hc]
      · have h' : G.adj j ∩ insert i X = G.adj j ∩ X := by
          ext k
          by_cases he : k = i
          · simp [he, G.symm i j, hc]
          · simp [he]
        rw [h', ite_eq_right hc, add_zero]
    rw [sum_insert hi, h i, ite_eq_right (G.loop i), add_zero, edges_add G i X hi]
    simp_rw [h]
    rw [sum_add_distrib, ← card_filter, filter_mem_eq_inter, inter_comm X, ih]
    omega

theorem down_sum (X S : Finset T) : ∑ i ∈ S, down X i = (#(S ∩ X) : ℝ) := by
  simp only [down, sum_boole, filter_mem_eq_inter]

variable [Fintype T]

theorem field_energy (X : Finset T) :
    ∑ i, spin X i = (Fintype.card T : ℝ) - 2*X.card := by
  simp only [spin, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
    ← mul_sum, down_sum, univ_inter]

theorem vertical_energy (X Y : Finset T) :
    ∑ i, spin X i * spin Y i =
      (Fintype.card T : ℝ) - 2*X.card - 2*Y.card + 4*#(Y ∩ X) := by
  have he (i : T) : spin X i * spin Y i =
      1 - 2*down X i - 2*down Y i + 4*down (Y ∩ X) i := by
    by_cases h : i ∈ X <;> by_cases k : i ∈ Y <;> norm_num [spin, down, h,k]
  simp only [he, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    mul_one, ← mul_sum, down_sum, univ_inter]

theorem reverse_sum (G : Net T) (f : T → ℝ) :
    (∑ i, ∑ j ∈ G.adj i, f j) = ∑ j, ((G.adj j).card:ℝ) * f j := by
  have he (i : T) : (∑ j ∈ G.adj i, f j) = ∑ j, if j ∈ G.adj i then f j else 0 :=
    by rw [← sum_filter]; simp
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [G.symm j]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  simp

theorem horizontal_energy (P : Plane T) (hd : ∀ i, #(P.adj i) = 4) (X : Finset T) :
    (∑ i, ∑ j ∈ P.adj i, spin X i * spin X j) / 2 =
      2*(Fintype.card T : ℝ) - 8*X.card + 4*edges P.toNet X := by
  have he (i j : T) : spin X i * spin X j =
      1 - 2*down X i - 2*down X j + 4*(down X i * down X j) := by
    unfold spin
    ring
  have hm : ∑ i, ∑ j ∈ P.adj i, down X i * down X j =
      (2:ℝ) * edges P.toNet X := by
    simp_rw [← mul_sum, down_sum]
    rw [show (2:ℝ) * edges P.toNet X = ((2 * edges P.toNet X : ℕ):ℝ) by norm_cast,
      ← twice_edges, Nat.cast_sum]
    simp only [down, ite_mul, one_mul, zero_mul, ← sum_filter]
    simp
  simp only [← mul_sum, down_sum] at hm
  have hr := reverse_sum P.toNet (down X)
  simp only [hd, Nat.cast_ofNat, ← mul_sum, down_sum, univ_inter] at hr
  simp only [he, sum_add_distrib, sum_sub_distrib, sum_const, hd, card_univ,
    nsmul_eq_mul, mul_one, Nat.cast_ofNat, ← mul_sum, hm, hr, down_sum, univ_inter]
  ring

def step (P : Plane T) (κ h : ℝ) (X Y : Finset T) :=
  exp (κ*((∑ i, ∑ j ∈ P.adj i, spin Y i * spin Y j)/2 + ∑ i, spin X i * spin Y i) +
    h * ∑ i, spin Y i)

def baseline (T : Type) [Fintype T] (κ h : ℝ) :=
  exp ((3*κ+h)*(Fintype.card T : ℝ))
def diag (κ : ℝ) (X : Finset T) := exp (-2*κ*(X.card:ℝ))

omit [Fintype T] in
theorem monomial_matrix (P : Plane T) (u z : ℝ) (X Y : Finset T) :
    matrix P u z X Y = z^Y.card * (1+u)^(edges P.toNet Y) * (1+u)^#(Y ∩ X) := by
  have h (i : T) : 1+u*single i X = if i ∈ X then (1+u) else 1 := by
    by_cases hi : i ∈ X <;> simp [single, hit, hi]
  unfold matrix wt
  simp_rw [h]
  rw [← prod_filter, filter_mem_eq_inter, prod_const]

theorem step_eq (P : Plane T) (hd : ∀ i, #(P.adj i) = 4) (κ h : ℝ) (X Y : Finset T) :
    step P κ h X Y = baseline T κ h * (diag κ X / diag κ Y) *
      matrix P (bond κ) (activity κ h) X Y := by
  unfold step
  rw [horizontal_energy P hd, vertical_energy, field_energy, monomial_matrix]
  unfold baseline diag activity bond
  rw [add_sub_cancel, ← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_sub]
  simp only [← exp_add]
  congr 1
  ring

theorem physical_evolve (P : Plane T) (hd : ∀ i, #(P.adj i) = 4)
    (κ h : ℝ) (v : Fn T) (X : Finset T) :
    evolve (step P κ h) (fun y => diag κ y * v y) X =
      baseline T κ h * diag κ X * evolve (matrix P (bond κ) (activity κ h)) v X := by
  unfold evolve
  rw [mul_sum]
  refine sum_congr rfl fun Y _ => ?_
  rw [step_eq P hd]
  have hp : 0 < diag κ Y := exp_pos _
  field_simp

theorem physical_kernel (P : Plane T) (hd : ∀ i, #(P.adj i) = 4)
    (κ h : ℝ) (v : Fn T) :
    kernel (step P κ h) (fun y => diag κ y * v y) =
      kernel (matrix P (bond κ) (activity κ h)) v := by
  funext X Y
  unfold kernel
  rw [physical_evolve P hd, step_eq P hd]
  have hb : 0 < baseline T κ h := exp_pos _
  have hx : 0 < diag κ X := exp_pos _
  have hy : 0 < diag κ Y := exp_pos _
  field_simp

def mass (P : Plane T) (u z : ℝ) (v : Fn T) (X : Finset T) :=
  matrix P u z ∅ X * (v X)^2

theorem gas_balance (P : Plane T) (u z : ℝ) (v : Fn T) {lam : ℝ}
    (he : ∀ X, evolve (matrix P u z) v X = lam * v X)
    (hv : ∀ X, 0 < v X) (X Y : Finset T) :
    mass P u z v X * kernel (matrix P u z) v X Y =
    mass P u z v Y * kernel (matrix P u z) v Y X := by
  unfold mass kernel
  rw [he, he, monomial_matrix, monomial_matrix, monomial_matrix, monomial_matrix,
    inter_comm X Y, inter_empty, inter_empty, card_empty]
  have hx := hv X
  have hy := hv Y
  field_simp

/-- Actual ±1 Ising transfer matrix, with the Perron scalar restored.
No spectral or probability estimate occurs among the hypotheses. -/
theorem ising_operator (n : ℕ) [NeZero n] (hn : 3 ≤ n) {κ h p : ℝ}
    (hr : Regime p (bond κ) (activity κ h)) :
    ∃ (w : Fn (Mom n)) (lam : ℝ), (∀ x, 0 < w x) ∧ 0 < lam ∧
      (∀ x, evolve (step (square n) κ h) w x = lam * w x) ∧
      Perturbs (transition (step (square n) κ h) w) (proj (Mom n) p)
        (lead p (bond κ) (activity κ h)) (err p (bond κ) (activity κ h)) := by
  obtain ⟨v,a,hv,_,ha,he,_,H⟩ := cylinder_transfer (square n) hr
  refine ⟨fun y => diag κ y * v y, baseline (Mom n) κ h * a, fun x =>
    mul_pos (exp_pos _) (hv x), mul_pos (exp_pos _) ha, ?_, ?_⟩
  · intro x
    rw [physical_evolve _ (square_degree n hn), he]
    ring
  · unfold transition read
    rw [physical_kernel _ (square_degree n hn)]
    exact H

theorem ising_separation (n : ℕ) [NeZero n] (hn : 3 ≤ n) {κ h p : ℝ}
    (hr : Regime p (bond κ) (activity κ h)) :
    ∃ (w : Fn (Mom n)) (lam : ℝ), (∀ x, 0 < w x) ∧ 0 < lam ∧
      (∀ x, evolve (step (square n) κ h) w x = lam * w x) ∧
      (∀ (S : Spectrum n), Decomposition S (transition (step (square n) κ h) w) →
        Separated S (lead p (bond κ) (activity κ h)) (err p (bond κ) (activity κ h))) := by
  obtain ⟨w,lam,hw,hp,he,H⟩ := ising_operator n hn hr
  exact ⟨w,lam,hw,hp,he,fun _ D => layer_separation D hr H⟩

end Spin

#print axioms Spin.square_degree
#print axioms Spin.twice_edges
#print axioms Spin.down_sum
#print axioms Spin.field_energy
#print axioms Spin.vertical_energy
#print axioms Spin.reverse_sum
#print axioms Spin.horizontal_energy
#print axioms Spin.monomial_matrix
#print axioms Spin.step_eq
#print axioms Spin.physical_evolve
#print axioms Spin.physical_kernel
#print axioms Spin.gas_balance
#print axioms Spin.ising_operator
#print axioms Spin.ising_separation
