import GlueLattice

/-! The physical square-layer spin sum with axial shift w. -/
noncomputable section
namespace FieldGlue.Box
open Finset IsingCover IsingBand WindingBand TransferBridge
variable {t n : ℕ} [NeZero t] [NeZero n]

def encode (t n : ℕ) : Layers t n ≃ IsingCover.Spin (Pt t n n) where
  toFun s p := if p.2 ∈ s p.1 then false else true
  invFun z j := univ.filter fun i => z (j,i) = false
  left_inv s := by ext j i; simp
  right_inv z := by ext p; simp

omit [NeZero n] [NeZero t] in
theorem atom (s : Layers t n) (p : Pt t n n) :
    IsingCover.spin (encode t n s p) = Spin.spin (s p.1) p.2 := by
  by_cases he : p.2 ∈ s p.1 <;> norm_num [IsingCover.spin,encode,Spin.spin,Spin.down,he]

theorem energy (s : Layers t n) (k h : ℝ) (w : Mom n) :
    (lattice t w k h).weight (encode t n s) = Real.exp (spinEnergy k h w s) := by
  rw [IsingCover.Graph.weight_exp]
  congr 1
  rw [spinEnergy,Fintype.sum_prod_type,Fintype.sum_prod_type (α₁ := Pt t n n),
    Fintype.sum_prod_type (α₁ := Fin t),← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have vert :
      ∑ i : Mom n, k * Spin.spin (s j) i *
        Spin.spin (s (j+1)) (if j+1=0 then i-w else i) =
      k * ∑ i : Mom n, Spin.spin (s j) (jump w j+i) * Spin.spin (s (j+1)) i := by
    rw [mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.addLeft (jump w j)) _ _ fun i => ?_
    by_cases h : j+1=0 <;> simp [jump,h,mul_assoc]
  rw [← vert,inPlane]
  simp [lattice,Fin.sum_univ_three,advance,atom,sum_add_distrib]
  ring

theorem shift_Z (hn : 3 ≤ n) (k h : ℝ) (w : Mom n) :
    (lattice t w k h).Z = shiftedZ k h t w := by
  rw [spin_sum hn,Graph.Z]
  exact (Fintype.sum_equiv (encode t n) _ _ fun s => (energy s k h w).symm).symm

end FieldGlue.Box
#print axioms FieldGlue.Box.atom
#print axioms FieldGlue.Box.energy
#print axioms FieldGlue.Box.shift_Z

