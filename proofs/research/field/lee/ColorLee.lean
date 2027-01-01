import ColorActivity
import IsingBounds.SharpBox

/-! A single logarithmic series for every positive uniform field on a
fixed finite graph. The coefficients have the sharp 1/j majorant. -/
noncomputable section
open Finset Real IsingBounds
namespace IsingCover.Graph

theorem moment_le (b : Box) (j : ℕ) : |b.G j| ≤ 1 := by
  unfold Box.G IsingBounds.moment
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, b.w i := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul,abs_of_nonneg (b.w_nonneg i)]
      exact mul_le_of_le_one_right (b.w_nonneg _) (abs_cos_le_one _)
    _ = 1 := b.w_sum

theorem partition_series {N : ℕ} {A : Finset (Fin N) → ℝ} (ha : Ferro A) :
    ∃ a : ℕ → ℝ, a 0 = 0 ∧ (∀ j, |a j| ≤ 1 / (j:ℝ)) ∧
      ∀ r : ℝ, 0 ≤ r → r < 1 → 0 < partition A r ∧
        log (partition A r) = -(N:ℝ) * (∑' j, a j * r^j) := by
  rcases Nat.eq_zero_or_pos N with h|h
  · subst N
    refine ⟨fun _ => 0,rfl,fun j => by simp,?_⟩
    intro r _ _
    have hA : partition A r = 1 := by
      unfold partition
      rw [sum_eq_single ∅]
      · simp [ha.empty]
      · intro S _ hS
        exact (hS (Subsingleton.elim _ _)).elim
      · exact fun h => False.elim (h (mem_univ _))
    simp [hA]
  let b := boxOfDisk h A ha.empty ha.nonneg ha.compl (fun _ hz => ha.disk hz)
  refine ⟨fun j => b.G j / (j:ℝ),by simp,?_,?_⟩
  · intro j
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j)]
    exact div_le_div_of_nonneg_right (moment_le b j) (Nat.cast_nonneg _)
  intro r hr h1
  refine ⟨b.partition_pos hr,?_⟩
  have hs : HasSum (fun j : ℕ => b.G j / (j:ℝ) * r^j) (-b.p r) := by
    simp only [div_mul_eq_mul_div]
    exact Sharp.box_sum b hr h1
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast h.ne'
  rw [hs.tsum_eq]
  change log (partition A r) = -(N:ℝ) * -(log (partition A r) / N)
  rw [neg_mul_neg,mul_div_cancel₀ _ hn]

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (G : Graph V E)

theorem lee_sharp (hK : ∀ e, 0 ≤ G.K e) :
    ∃ a : ℕ → ℝ, a 0 = 0 ∧ (∀ j, |a j| ≤ 1 / (j:ℝ)) ∧
      ∀ h : ℝ, 0 < h → log (G.withField h).Z =
        (∑ e, G.K e) + (Fintype.card V : ℝ)*h -
          (Fintype.card V : ℝ)*(∑' j, a j * (exp (-2*h))^j) := by
  let p := Fintype.equivFin V
  obtain ⟨a,h₀,ha,hs⟩ := partition_series (G.ferro p hK univ)
  refine ⟨a,h₀,ha,?_⟩
  intro h hh
  obtain ⟨hp,he⟩ := hs (exp (-2*h)) (exp_pos _).le (exp_lt_one_iff.2 (by linarith))
  rw [G.Z_config p,log_mul (exp_pos _).ne' hp.ne',log_exp,he,neg_mul,sub_eq_add_neg]

theorem lee (hK : ∀ e, 0 ≤ G.K e) :
    ∃ a : ℕ → ℝ, a 0 = 0 ∧ (∀ j, |a j| ≤ 1) ∧
      ∀ h : ℝ, 0 < h → log (G.withField h).Z =
        (∑ e, G.K e) + (Fintype.card V : ℝ)*h -
          (Fintype.card V : ℝ)*(∑' j, a j * (exp (-2*h))^j) := by
  obtain ⟨a,h₀,ha,hs⟩ := G.lee_sharp hK
  refine ⟨a,h₀,?_,hs⟩
  intro j
  rcases Nat.eq_zero_or_pos j with rfl|hj
  · simp [h₀]
  exact (ha j).trans (div_le_self zero_le_one (by exact_mod_cast hj))

end IsingCover.Graph
#print axioms IsingCover.Graph.partition_series
#print axioms IsingCover.Graph.lee_sharp
#print axioms IsingCover.Graph.lee
