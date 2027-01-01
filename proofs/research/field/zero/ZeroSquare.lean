import ZeroSeam
import ZeroRate
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open FieldGlue
variable [Fintype V] [Fintype E] (G : Graph V E)

theorem switch_two (a : Config V E) {x y : V} (ha : FieldParity.Empty G a)
    (hy : y ∈ block G a x) : pinned G (pair x y) (pair x y) a := by
  refine ⟨?_,collective G (x:=x) ?_ ?_⟩
  · intro u
    rw [ha,one_mul,signs,pair_sign]
    cases u x <;> cases u y <;> norm_num [ε]
  · by_cases h : x = y <;> simp [pair,h]
  unfold pair
  split
  · exact empty_subset _
  exact insert_subset (by simp) (singleton_subset_iff.mpr hy)

variable [DecidableEq E] {I : Type} [Fintype I] {f : Mask E} {q : ℝ}

theorem squares (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    (x y : I → V)
    (ho : ∀ a, FieldParity.Empty G a → (odd G a f).Nonempty →
      ∃ i, y i ∈ block G a (x i)) (hq : ∀ i, avg G (pair (x i) (y i)) ≤ q) :
    1 - G.coverZ f / G.Z^2 ≤ Fintype.card I * q^2 := by
  let p i := pair (x i) (y i)
  let W i a := if pinned G (p i) (p i) a then mass G a / G.Z^2 else 0
  have hn (i : I) (a) : 0 ≤ W i a :=
    ite_nonneg (div_nonneg (mass_nonneg G hk hh a) (sq_nonneg _)) le_rfl
  rw [seam_event]
  calc
    _ ≤ ∑ a, ∑ i, W i a := by
      apply sum_le_sum
      intro a _
      by_cases he : FieldParity.Empty G a
      · rw [prob,ite_eq_left he]
        split
        · rename_i h
          obtain ⟨i,hi⟩ := ho _ he h
          rw [mul_one]
          apply le_trans _ (single_le_sum (f:=fun j => W j a) (fun j _ => hn j a) (mem_univ i))
          exact le_of_eq (ite_eq_left (switch_two G a he hi)).symm
        rw [mul_zero]
        exact sum_nonneg fun i _ => hn i a
      rw [prob,ite_eq_right he,zero_mul]
      exact sum_nonneg fun i _ => hn i a
    _ ≤ ∑ _ : I, q^2 := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      have hs := pow_le_pow_left₀ (gks₁ G hk hh _) (hq i) 2
      simp only [W,←sum_filter,←sum_div,pinned_sum]
      simpa only [p,avg,div_pow,←sq] using hs
    _ = _ := by simp

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.switch_two
#print axioms FieldParity.Local.Zero.squares
