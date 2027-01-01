import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

open Finset
noncomputable section
namespace Spin

/-! # The cubic down-spin gas, with arbitrary finite cross-section

S is the set of occupied vertices. An occupied edge has multiplier 1+u.
The bit g i X specifies a prescribed neighbor of vertex i, or zero when
there is no such neighbor. The coordination bound enters only later. -/

structure Net (V : Type) where
  adj : V → Finset V
  symm : ∀ i j, i ∈ adj j ↔ j ∈ adj i
  loop : ∀ i, i ∉ adj i
  degree : ∀ i, (adj i).card ≤ 6

variable {V X : Type} [DecidableEq V]

def edges (G : Net V) (S : Finset V) :=
  (∑ i ∈ S, (G.adj i ∩ S).card) / 2

theorem edges_add (G : Net V) (i : V) (S : Finset V) (hi : i ∉ S) :
    edges G (insert i S) = edges G S + (G.adj i ∩ S).card := by
  have h (j : V) : #(G.adj j ∩ insert i S) =
      #(G.adj j ∩ S) + if j ∈ G.adj i then 1 else 0 := by
    by_cases hc : j ∈ G.adj i
    · have h' : G.adj j ∩ insert i S = insert i (G.adj j ∩ S) := by
        ext k
        by_cases he : k = i
        · simp [he, (G.symm i j).mpr hc]
        · simp [he]
      rw [h', card_insert_of_notMem (by simp [hi]), ite_eq_left hc]
    · have h' : G.adj j ∩ insert i S = G.adj j ∩ S := by
        ext k
        by_cases he : k = i
        · simp [he, G.symm i j, hc]
        · simp [he]
      rw [h', ite_eq_right hc, add_zero]
  unfold edges
  rw [sum_insert hi, h i, ite_eq_right (G.loop i), add_zero]
  simp_rw [h]
  rw [sum_add_distrib, ← card_filter, filter_mem_eq_inter, inter_comm S]
  rw [show #(G.adj i ∩ S) +
       ((∑ j ∈ S, #(G.adj j ∩ S)) + #(G.adj i ∩ S)) =
       (∑ j ∈ S, #(G.adj j ∩ S)) + 2 * #(G.adj i ∩ S) by omega]
  exact Nat.add_mul_div_left _ _ (by decide)

def wt (G : Net V) (g : V → X → ℝ) (u z : ℝ) (x : X) (S : Finset V) :=
  z ^ S.card * (1+u) ^ edges G S * ∏ i ∈ S, (1 + u * g i x)

theorem wt_add (G : Net V) (g : V → X → ℝ) (u z : ℝ) (x : X)
    (i : V) (S : Finset V) (hi : i ∉ S) :
    wt G g u z x (insert i S) = z * (1 + u*g i x) *
      ((1+u) ^ #(G.adj i ∩ S) * wt G g u z x S) := by
  unfold wt
  rw [card_insert_of_notMem hi, edges_add G i S hi, prod_insert hi, pow_succ, pow_add]
  ring

def hit (A S : Finset V) : ℝ := if A ⊆ S then 1 else 0

theorem expansions (N S : Finset V) (u : ℝ) :
    (1 + u) ^ #(N ∩ S) = ∑ B ∈ N.powerset, u ^ B.card * hit B S := by
  calc
    _ = ∏ _i ∈ N ∩ S, (1 + u) := (prod_const _).symm
    _ = ∏ i ∈ N, (1 + if i ∈ S then u else 0) := by
      rw [← filter_mem_eq_inter, prod_filter]
      exact prod_congr rfl fun i _ => by split <;> simp
    _ = _ := by
      rw [prod_one_add]
      apply sum_congr rfl
      intro B _
      rw [prod_ite_zero, prod_const]
      change (if B ⊆ S then _ else _) = _
      unfold hit
      split <;> simp

theorem hit_diff (i : V) (A S : Finset V) :
    hit A S - hit (insert i A) S = if i ∉ S then hit A S else 0 := by
  by_cases h : i ∈ S <;> simp [hit, insert_subset_iff, h]

theorem hit_pair (A B S : Finset V) : hit (A ∪ B) S = hit A S * hit B S := by
  by_cases h : A ⊆ S <;> simp [hit, union_subset_iff, h]

variable [Fintype V]

def part (G : Net V) (g : V → X → ℝ) (u z : ℝ) (x : X) :=
  ∑ S, wt G g u z x S

theorem part_pos (G : Net V) {g : V → X → ℝ} {u z : ℝ}
    (hg : ∀ i x, 0 ≤ g i x) (hu : 0 ≤ u) (hz : 0 ≤ z) (x : X) :
    0 < part G g u z x := by
  apply sum_pos'
  · intro S _
    unfold wt
    exact mul_nonneg (by positivity) (prod_nonneg fun i _ =>
      add_nonneg zero_le_one (mul_nonneg hu (hg i x)))
  · exact ⟨∅, mem_univ _, by simp [wt, edges]⟩

def moment (G : Net V) (g : V → X → ℝ) (u z : ℝ) (A : Finset V) (x : X) :=
  ∑ S, hit A S * (wt G g u z x S / part G g u z x)

theorem moment_empty (G : Net V) {g : V → X → ℝ} {u z : ℝ}
    (hg : ∀ i x, 0 ≤ g i x) (hu : 0 ≤ u) (hz : 0 ≤ z) (x : X) :
    moment G g u z ∅ x = 1 := by
  have hp := part_pos G hg hu hz x
  simp only [moment, hit, empty_subset, ite_true, one_mul, div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ hp.ne'

/-- The single-site equation follows by pairing configurations with and
without i. No inverse in a function algebra is needed. -/
theorem toggle (G : Net V) (g : V → X → ℝ) (u z : ℝ)
    (i : V) (A : Finset V) (hi : i ∉ A) (x : X) :
    moment G g u z (insert i A) x = z * (1 + u*g i x) *
      ∑ S : Finset V with i ∉ S,
        (1+u) ^ #(G.adj i ∩ S) * hit A S * (wt G g u z x S / part G g u z x) := by
  unfold moment
  have h : (∑ S, hit (insert i A) S * (wt G g u z x S / part G g u z x)) =
      ∑ S : Finset V with i ∈ S, hit (insert i A) S *
        (wt G g u z x S / part G g u z x) := by
    rw [sum_filter]
    refine sum_congr rfl fun S _ => ?_
    by_cases h' : i ∈ S <;> simp [h', hit, insert_subset_iff]
  rw [h, mul_sum]
  symm
  refine sum_bij' (fun S _ => insert i S) (fun S _ => S.erase i)
    (by simp) (by simp) ?_ ?_ ?_
  · intro S hS
    exact erase_insert (mem_filter.mp hS).2
  · intro S hS
    exact insert_erase (mem_filter.mp hS).2
  · intro S hS
    rw [wt_add G g u z x i S (mem_filter.mp hS).2]
    simp only [hit, insert_subset_iff, mem_insert, true_or, true_and, subset_insert_iff_of_notMem hi]
    ring

theorem local_eq (G : Net V) (g : V → X → ℝ) (u z : ℝ)
    (i : V) (A : Finset V) (hi : i ∉ A) (x : X) :
    moment G g u z (insert i A) x = z * (1+u*g i x) *
      ∑ B ∈ (G.adj i).powerset, u^B.card *
        (moment G g u z (A ∪ B) x - moment G g u z (insert i (A ∪ B)) x) := by
  rw [toggle G g u z i A hi x]
  congr 1
  simp only [moment, ← sum_sub_distrib, ← sub_mul, hit_diff]
  simp only [hit_pair]
  simp_rw [mul_sum]
  rw [sum_comm (s := (G.adj i).powerset), sum_filter]
  apply sum_congr rfl
  intro S _
  split
  next =>
    simp only [expansions, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  next => simp

end Spin

#print axioms Spin.edges_add
#print axioms Spin.wt_add
#print axioms Spin.expansions
#print axioms Spin.hit_diff
#print axioms Spin.hit_pair
#print axioms Spin.part_pos
#print axioms Spin.moment_empty
#print axioms Spin.toggle
#print axioms Spin.local_eq
