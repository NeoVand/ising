import WindMinimum
import Mathlib.Analysis.Subadditive

/-!
# Constructing the directional rate by subadditivity

A bounded positive half-covariance with normalized supermultiplicativity
supplies the rate field of Bulk automatically. Identification of this
rate with the chosen ambient norm is a separate geometric input.
-/
open Filter IsingTower
open scoped Topology
noncomputable section
namespace IsingWind

variable {B : Type*} [AddCommGroup B]

structure Correlation (B : Type*) [AddCommGroup B] where
  F : B → ℝ
  pos : ∀ x, 0 < F x
  bound : ∀ x, F x ≤ 1
  super : ∀ x y, F x * F y ≤ F (x+y) * F 0

namespace Correlation

variable (C : Correlation B)

def cost (w : B) (n : ℕ) := -Real.log (C.F (n • w))

theorem sub (w : B) : Subadditive (C.cost w) := by
  intro m n
  have hp := C.pos (m • w)
  have hq := C.pos (n • w)
  have he := (C.super (m • w) (n • w)).trans
    (mul_le_of_le_one_right (C.pos _).le (C.bound 0))
  have hh := Real.log_le_log (mul_pos hp hq) he
  rw [Real.log_mul hp.ne' hq.ne'] at hh
  unfold cost
  rw [add_smul]
  linarith

def ξ (w : B) := (C.sub w).lim

theorem limit (w : B) :
    Tendsto (fun n : ℕ => C.cost w n / n) atTop (𝓝 (C.ξ w)) := by
  apply (C.sub w).tendsto_lim
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (C.pos _).le (C.bound _)))
    (Nat.cast_nonneg _)

theorem rate (w : B) : Rate (fun n => C.F (n • w)) (C.ξ w) := by
  constructor
  · intro a ha
    filter_upwards [(C.limit w).eventually (lt_mem_nhds ha),eventually_gt_atTop (0:ℕ)]
      with n hn hp
    have h := (lt_div_iff₀ (by exact_mod_cast hp : (0:ℝ) < n)).mp hn
    unfold cost at h
    exact (Real.exp_log (C.pos (n • w))).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
  intro b hb
  filter_upwards [(C.limit w).eventually (gt_mem_nhds hb),eventually_gt_atTop (0:ℕ)]
    with n hn hp
  have h := (div_lt_iff₀ (by exact_mod_cast hp : (0:ℝ) < n)).mp hn
  unfold cost at h
  exact (Real.exp_le_exp.mpr (by linarith : -b * (n:ℝ) ≤ Real.log (C.F (n • w)))).trans_eq (Real.exp_log (C.pos _))

def bulk : Bulk B := ⟨C.F,C.ξ,C.pos,C.super,C.rate⟩

end Correlation
end IsingWind

#print axioms IsingWind.Correlation.sub
#print axioms IsingWind.Correlation.limit
#print axioms IsingWind.Correlation.rate
#print axioms IsingWind.Correlation.bulk
