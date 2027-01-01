import CyclicLinks

/-! Exact elimination of disjoint local success factors under
unnormalized product weights. This avoids conditioning on a rare event. -/
noncomputable section
open Finset
namespace IsingCyclic
variable {I J K : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq K]

def moment (q : I → J → ℝ) (H : K → I → J → ℝ) (s : Finset K) (d : ℝ) :=
  ∑ x : I → J, (∏ i, q i (x i)) * ∏ k ∈ s, (1 - d*(∏ i, H k i (x i)))

theorem moment_add (q : I → J → ℝ) (H : K → I → J → ℝ) (s : Finset K)
    (d : ℝ) {k : K} (hk : k ∉ s) :
    moment q H (insert k s) d =
      moment q H s d - d * moment (fun i j => q i j * H k i j) H s d := by
  unfold moment
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [prod_insert hk,prod_mul_distrib]
  ring

/-- Exact partition sum with one scalar penalty per successful disjoint test. -/
theorem disjoint_moment (q : I → J → ℝ) (H : K → I → J → ℝ) (s : Finset K)
    (d : ℝ) (U : K → I → ℝ)
    (hU : ∀ k ∈ s, ∀ i, ∑ j, q i j * H k i j = (∑ j, q i j)*U k i)
    (h1 : ∀ k ∈ s, ∀ i, (∀ j, H k i j = 1) → U k i = 1)
    (hd : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → ∀ i, (∀ j, H k i j = 1) ∨ (∀ j, H l i j = 1)) :
    moment q H s d =
      (∏ i, ∑ j, q i j) * ∏ k ∈ s, (1 - d * ∏ i, U k i) := by
  induction s using Finset.induction_on generalizing q with
  | empty =>
    simp only [moment,prod_empty,mul_one]
    exact (Fintype.prod_sum q).symm
  | @insert k s hk ih =>
    have a l (hl : l ∈ s) : l ∈ insert k s := mem_insert_of_mem hl
    have U' l hl := h1 l (a l hl)
    have hd' l hl t ht := hd l (a l hl) t (a t ht)
    have upd : ∀ l ∈ s, ∀ i, ∑ j, q i j * H k i j * H l i j =
        (∑ j, q i j * H k i j)*U l i := by
      intro l hl i
      rcases hd k (mem_insert_self _ _) l (a l hl) (ne_of_mem_of_not_mem hl hk).symm i with h|h
      · simp only [h,mul_one]
        exact hU l (a l hl) i
      · simp only [h,U' l hl i h,mul_one]
    rw [moment_add q H s d hk, ih q (fun l hl => hU l (a l hl)) U' hd', ih _ upd U' hd',
      prod_insert hk]
    simp only [hU k (mem_insert_self _ _),prod_mul_distrib]
    ring

end IsingCyclic
#print axioms IsingCyclic.moment_add
#print axioms IsingCyclic.disjoint_moment
