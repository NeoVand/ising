import ColorLattice
import ChainCharacter
import ChainConvergence
noncomputable section
open IsingCover IsingCover.Periodic IsingWind IsingWind.Flat TilePressure
open Real Finset Filter Topology
open scoped Classical
namespace FieldColor


def cost (h : ℝ) (n : ℕ) := -log (1-penalty h n)
theorem cost_nonneg {n : ℕ} {h : ℝ} (hn : 0 < n) (hh : 0 < h) : 0 ≤ cost h n := by
  obtain ⟨ha,hb⟩ := penalty_bounds hh hn
  exact neg_nonneg.mpr (log_nonpos (by linarith) (by linarith))

theorem per_site {v n : ℕ} {x y c : ℝ} (hv : 0 < v) (hn : 0 < n) (hc : 0 ≤ c)
    (he : 0 ≤ 2*x-y ∧ 2*x-y ≤ ((v/n:ℕ):ℝ)*c) :
    0 ≤ x/v-y/(v*2) ∧ x/v-y/(v*2) ≤ c/(2*n) := by
  have hz : 0 < (v:ℝ) := by positivity
  have hs : ((v/n:ℕ):ℝ)*n ≤ (v:ℝ) := by exact_mod_cast Nat.div_mul_le_self v n
  rw [show x/v-y/(v*2) = (2*x-y)/(v*2) by field_simp]
  refine ⟨div_nonneg he.1 (by positivity), (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hs hc, mul_le_mul_of_nonneg_right he.2 (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]

theorem step {Γ Γ' : AddSubgroup Cubic} [Fintype (Cubic ⧸ Γ)] [DecidableEq (Cubic ⧸ Γ)]
    [Fintype (Cubic ⧸ Γ')] [DecidableEq (Cubic ⧸ Γ')] (c : Character Γ) (he : c.kernel = Γ')
    {n : ℕ} [NeZero n] (hΓ : Γ ≤ (reduce n).ker) {k : Fin 3 → ℝ} {h : ℝ}
    (hk : ∀ j, 0 ≤ k j) (hh : 0 < h) :
    0 ≤ pressure Γ axis k h - pressure Γ' axis k h ∧
    pressure Γ axis k h - pressure Γ' axis k h ≤ cost h n / (2*n) := by
  subst Γ'
  have hn := NeZero.pos n
  have hb := log_bounds _ (seam_local hΓ c k h) hn hh (fun _ => rfl) (fun e => hk e.2)
  unfold pressure Graph.pressure
  rw [c.graph_Z,Graph.lifted_Z,c.volume,Nat.cast_mul,Nat.cast_ofNat]
  exact per_site Fintype.card_pos hn (cost_nonneg hn hh) hb

end FieldColor
#print axioms FieldColor.cost_nonneg
#print axioms FieldColor.per_site
#print axioms FieldColor.step
