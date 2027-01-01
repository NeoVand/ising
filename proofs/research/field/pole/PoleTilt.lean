import PoleCone

/-! Chernoff control of all renewal endpoints. The empty sequence occurs
only at height zero. The input is a tilted subprobability for one block. -/
noncomputable section
open Finset Real IsingBand WindingBand
namespace Pole
variable {p : Law} {θ : ℝ}

structure Positive (p : Law) : Prop where
  nonneg : ∀ j x, 0 ≤ (p j).coeff x
  no_zero : p 0 = 0

def Axis (d : Offset → ℝ) : Prop :=
  d = (fun u => (u.1:ℝ)) ∨ d = (fun u => -(u.1:ℝ)) ∨
  d = (fun u => (u.2:ℝ)) ∨ d = (fun u => -(u.2:ℝ))

def weight (θ : ℝ) (d : Offset → ℝ) (j : ℕ) (x : Offset) :=
  exp (θ * (d x - (j:ℝ)/8))

def Tilt (p : Law) (θ : ℝ) : Prop :=
  ∀ d, Axis d → ∀ t : ℕ, (∑ j ∈ range (t+1), ∑ u ∈ (p j).coeff.support,
    (p j).coeff u * weight θ d j u) ≤ 1

def reach (p : Law) (b t : ℕ) (x : Offset) :=
  ∑ j ∈ range (b+1), (blocks p j t).coeff x

theorem reach_step (p : Law) (b t : ℕ) (x : Offset) :
    reach p (b+1) t x = (∑ j ∈ range (t+1), ∑ u ∈ (p j).coeff.support,
      (p j).coeff u * reach p b (t-j) (-u+x)) + (blocks p 0 t).coeff x := by
  rw [reach,sum_range_succ']
  apply congrArg (· + _)
  simp only [block_step,reach,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_comm

theorem weight_split {d : Offset → ℝ} (hd : Axis d) {j t : ℕ} (hj : j ≤ t)
    (x u : Offset) :
    weight θ d t x = weight θ d j u * weight θ d (t-j) (-u+x) := by
  unfold weight
  rw [← exp_add,Nat.cast_sub hj]
  congr 1
  rcases hd with rfl|rfl|rfl|rfl <;> simp only [Prod.fst_add,Prod.snd_add,
    Prod.fst_neg,Prod.snd_neg,Int.cast_add,Int.cast_neg] <;> ring

theorem Positive.positive_block (hp : Positive p) (b t : ℕ) (x : Offset) :
    0 ≤ (blocks p b t).coeff x := by
  induction b generalizing t x with
  | zero => rw [block_zero]; split <;> simp
  | succ b ih =>
    rw [block_step]
    exact sum_nonneg fun j _ => sum_nonneg fun u _ => mul_nonneg (hp.nonneg _ _) (ih _ _)

theorem Tilt.reach_bound (htilt : Tilt p θ) (hp : Positive p) (b t : ℕ)
    {d : Offset → ℝ} (hd : Axis d) (x : Offset) :
    reach p b t x * weight θ d t x ≤ 1 := by
  have aux (j : ℕ) (u : Offset) : (blocks p 0 j).coeff u * weight θ d j u ≤ 1 := by
    rw [block_zero]
    split
    · next h => obtain ⟨rfl,rfl⟩ := h; rcases hd with rfl|rfl|rfl|rfl <;> simp [weight]
    · simp
  induction b generalizing t x with
  | zero => simpa [reach] using aux t x
  | succ b ih =>
    rw [reach_step]
    by_cases ht : t = 0
    · subst t
      simpa [hp.no_zero] using aux 0 x
    rw [block_zero,ite_eq_right (fun h => ht h.1),add_zero,sum_mul]
    refine le_trans ?_ (htilt d hd t)
    refine sum_le_sum fun j hj => ?_
    rw [sum_mul]
    refine sum_le_sum fun u _ => ?_
    rw [weight_split hd (Nat.le_of_lt_succ (mem_range.mp hj)) x u]
    calc
      _ = (p j).coeff u * weight θ d j u *
        (reach p b (t-j) (-u+x) * weight θ d (t-j) (-u+x)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (hp.nonneg _ _) (exp_pos _).le) (ih _ _)

theorem Positive.unrooted_bound (hp : Positive p) (t : ℕ) (x : Offset) :
    0 ≤ (unrooted p t).coeff x ∧ (unrooted p t).coeff x ≤ reach p t t x := by
  rw [unrooted_apply,reach,sum_range_succ']
  constructor
  · exact sum_nonneg fun j _ => mul_nonneg (by positivity) (hp.positive_block _ _ _)
  · refine le_add_of_le_of_nonneg ?_ (hp.positive_block _ _ _)
    exact sum_le_sum fun j _ => mul_le_of_le_one_left (hp.positive_block _ _ _)
      (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos j))

end Pole
#print axioms Pole.reach_step
#print axioms Pole.weight_split
#print axioms Pole.Positive.positive_block
#print axioms Pole.Tilt.reach_bound
#print axioms Pole.Positive.unrooted_bound
