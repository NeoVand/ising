import Homogeneous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.GroupTheory.OrderOfElement

open IsingWind IsingWind.Flat Spin Finset Real Filter
open scoped Topology
noncomputable section
namespace BulkBridge

variable {p u z : ℝ} (hr : Regime p u z)

def Ambient (_hr : Regime p u z) := Vec

instance : AddCommGroup (Ambient hr) := inferInstanceAs (AddCommGroup Vec)
instance : Module ℝ (Ambient hr) := inferInstanceAs (Module ℝ Vec)
instance : FiniteDimensional ℝ (Ambient hr) := inferInstanceAs (FiniteDimensional ℝ Vec)
instance : Norm (Ambient hr) := ⟨stable hr⟩

theorem core : NormedSpace.Core ℝ (Ambient hr) where
  norm_nonneg := stable_nonneg hr
  norm_triangle := stable_add hr
  norm_smul := stable_scale hr
  norm_eq_zero_iff := stable_eq_zero hr

instance : NormedAddCommGroup (Ambient hr) := NormedAddCommGroup.ofCore (core hr)
instance : NormedSpace ℝ (Ambient hr) := NormedSpace.ofCore (core hr)

def point : Cubic →+ Ambient hr := lift
theorem point_inj : Function.Injective (point hr) := by
  intro v w he
  ext i
  exact Int.cast_injective (α:=ℝ) (congrFun (show lift v = lift w from he) i)

theorem point_norm (x : Cubic) : ‖point hr x‖ = (physical hr).ξ x := stable_lift hr x

theorem separation {x : Cubic} (hx : x ≠ 0) : log 2 ≤ ‖point hr x‖ := by
  rw [point_norm]
  have h : 1 ≤ length₁ x := by
    by_contra! e
    apply hx
    simp [length₁,len,atSite] at e
    ext i
    fin_cases i <;> simp <;> omega
  exact (le_mul_of_one_le_left (log_nonneg (by norm_num)) (by exact_mod_cast h)).trans
    (comparison hr x).1

variable (Δ : AddSubgroup Cubic)
def periods := Δ.map (point hr)

instance closed : IsClosed (periods hr Δ : Set (Ambient hr)) := by
  apply Metric.isClosed_of_pairwise_le_dist (log_pos (by norm_num : (1:ℝ) < 2))
  intro a ha b hb hab
  obtain ⟨v,_,rfl⟩ := AddSubgroup.mem_map.mp ha
  obtain ⟨w,_,rfl⟩ := AddSubgroup.mem_map.mp hb
  rw [dist_eq_norm,← map_sub]
  exact separation hr (sub_ne_zero.mpr (fun e => hab (congrArg _ e)))

def embedding : Embedding Δ (periods hr Δ) := ⟨point hr,point_inj hr,rfl⟩

def cell : Cell (periods hr Δ) where
  m := log 2
  pos := log_pos (by norm_num)
  systole := by
    rintro ⟨x,hx⟩ hn
    obtain ⟨v,_,rfl⟩ := AddSubgroup.mem_map.mp hx
    apply separation hr
    intro hv
    exact hn (Subtype.ext (show point hr v = 0 by rw [hv,map_zero]))

theorem physical_metric (x : Cubic) :
    (physical hr).bulk.ξ x = ‖(embedding hr Δ).φ x‖ := (point_norm hr x).symm

end BulkBridge

#print axioms BulkBridge.core
#print axioms BulkBridge.point_inj
#print axioms BulkBridge.point_norm
#print axioms BulkBridge.separation
#print axioms BulkBridge.closed
#print axioms BulkBridge.embedding
#print axioms BulkBridge.cell
#print axioms BulkBridge.physical_metric
