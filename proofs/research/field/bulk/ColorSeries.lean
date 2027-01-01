import ColorFlip
noncomputable section
open IsingCover IsingCover.Periodic IsingWind IsingWind.Flat TilePressure
open Real Finset Filter Topology
open scoped Classical
namespace FieldColor


theorem cost_mono {h : ℝ} {n k : ℕ} (hh : 0 < h) (hn : 0 < n) (hk : n ≤ k) :
    cost h k ≤ cost h n :=
  neg_le_neg (log_le_log (sub_pos.mpr (penalty_bounds hh hn).2)
    (sub_le_sub_left (penalty_mono h hk) _))

def terms (h : ℝ) (n j : ℕ) := 3 * cost h (n*2^j)/(2*((n*2^j:ℕ):ℝ))

theorem compare {h : ℝ} {n : ℕ} (hh : 0 < h) (hn : 0 < n) (j : ℕ) :
    0 ≤ terms h n j ∧ terms h n j ≤ (3*cost h n/n)*((1/2:ℝ)^(j+1)) := by
  unfold terms
  have hs : 0 < n*2^j := by positivity
  refine ⟨div_nonneg (mul_nonneg (by norm_num) (cost_nonneg hs hh)) (by positivity),?_⟩
  have ht : n ≤ n*2^j := Nat.le_mul_of_pos_right _ (by positivity)
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (cost_mono hh hn ht)
    (by norm_num : (0:ℝ) ≤ 3)) (by positivity : (0:ℝ) ≤ 2*((n*2^j:ℕ):ℝ)))
  push_cast
  rw [one_div,inv_pow,pow_succ]
  exact le_of_eq (by field_simp)

theorem control {h : ℝ} {n : ℕ} (hh : 0 < h) (hn : 0 < n) :
    Summable (terms h n) ∧ ∑' j, terms h n j ≤ 3*cost h n/n := by
  let B : ℝ := 3*cost h n/n
  have hb : HasSum (fun j : ℕ => B*((1/2:ℝ)^(j+1))) B := by
    convert ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_left (B/2)) using 1
    · funext i
      rw [pow_succ]
      ring
    · ring
  have hs := Summable.of_nonneg_of_le (fun j => (compare hh hn j).1)
    (fun j => (compare hh hn j).2) hb.summable
  exact ⟨hs, (hs.tsum_le_tsum (fun j => (compare hh hn j).2) hb.summable).trans_eq hb.tsum_eq⟩

theorem telescope {p t : ℕ → ℝ} {P : ℝ} (hp : Tendsto p atTop (𝓝 P))
    (ht : Summable t) (he : ∀ i, 0 ≤ p i-p (i+1) ∧ p i-p (i+1) ≤ t i) :
    0 ≤ p 0 - P ∧ p 0 - P ≤ ∑' i, t i := by
  have hs (j : ℕ) : 0 ≤ p 0-p j ∧ p 0-p j ≤ ∑ i ∈ range j, t i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ]
      constructor <;> linarith [(he j).1,(he j).2,ih.1,ih.2]
  have hq : Tendsto (fun j => p 0-p j) atTop (𝓝 (p 0-P)) := tendsto_const_nhds.sub hp
  exact ⟨ge_of_tendsto hq (Eventually.of_forall fun j => (hs j).1),
    le_of_tendsto_of_tendsto hq ht.hasSum.tendsto_sum_nat (Eventually.of_forall fun j => (hs j).2)⟩

end FieldColor
#print axioms FieldColor.cost_mono
#print axioms FieldColor.compare
#print axioms FieldColor.control
#print axioms FieldColor.telescope
