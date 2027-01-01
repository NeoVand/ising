import TransferEnergy
import TransferPath
open Finset IsingBand IsingCover IsingCover.Periodic IsingWind IsingWind.Flat
noncomputable section
namespace TransferBridge
variable {m n : ℕ} [NeZero m] [NeZero n]
  {Γ : AddSubgroup Cubic}

def spins (e : (Cubic ⧸ Γ) ≃+ Box m n) : Layers m n ≃ Spin (Cubic ⧸ Γ) where
  toFun s v := if (e v).2 ∈ s (e v).1 then false else true
  invFun x t := univ.filter (fun i => x (e.symm (t,i)) = false)
  left_inv s := by ext t i; simp
  right_inv x := by ext v; simp

omit [NeZero m] [NeZero n] in
theorem spin_match (e : (Cubic ⧸ Γ) ≃+ Box m n) (s : Layers m n) (v : Cubic ⧸ Γ) :
    spin (spins e s v) = atom s (e v) := by
  by_cases h : (e v).2 ∈ s (e v).1 <;> norm_num [spin,spins,atom,Spin.spin,Spin.down,h]

variable [Fintype (Cubic ⧸ Γ)]

theorem weight (k h : ℝ) (e : (Cubic ⧸ Γ) ≃+ Box m n)
    (he : ∀ j, e (proj Γ (axis j)) = moves m n j) (s : Layers m n) :
    (lattice Γ axis (fun _ => k) h).weight (spins e s) = Real.exp (energy s k h) := by
  rw [Graph.weight_exp, energy, Fintype.sum_prod_type]
  congr 2
  · exact Fintype.sum_equiv e.toEquiv _ _ (fun i => by simp [lattice,spin_match])
  · refine Fintype.sum_equiv e.toEquiv _ _ (fun i => ?_)
    simp [lattice,spin_match,map_add,he]

variable [DecidableEq (Cubic ⧸ Γ)]

theorem partition (k h : ℝ) (hg : BoxPeriod Γ m n) (hn : 3 ≤ n) :
    (lattice Γ axis (fun _ => k) h).Z =
      Spin.periodicZ (Spin.step (Spin.square n) k h) m := by
  obtain ⟨e,he⟩ := coords hg
  rw [Graph.Z,← Equiv.sum_comp (spins e),cyclic]
  exact sum_congr rfl fun s _ => (weight k h e he s).trans (energy_weight hn s k h).symm


theorem box_pressure (k h : ℝ) (hg : BoxPeriod Γ m n) (hn : 3 ≤ n) :
    pressure Γ axis (fun _ => k) h =
      Real.log (Spin.periodicZ (Spin.step (Spin.square n) k h) m) / ((m:ℝ)*n^2) := by
  obtain ⟨e,_⟩ := coords hg
  rw [pressure,Graph.pressure,partition k h hg hn,Fintype.card_congr e.toEquiv]
  simp [Box,Mom,pow_two]

end TransferBridge
#print axioms TransferBridge.partition
#print axioms TransferBridge.box_pressure
