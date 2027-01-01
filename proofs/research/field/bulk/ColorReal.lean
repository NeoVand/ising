import ColorBoost
noncomputable section
open IsingCover IsingCover.Periodic IsingWind IsingWind.Flat TilePressure
open Real Finset Filter Topology
open scoped Classical
namespace FieldColor

theorem specific {Γ Γ' : AddSubgroup Cubic} [Fintype (Cubic ⧸ Γ)] [DecidableEq (Cubic ⧸ Γ)]
    [Fintype (Cubic ⧸ Γ')] [DecidableEq (Cubic ⧸ Γ')] (c : Character Γ) (he : c.kernel = Γ')
    {n : ℕ} (hn : 0 < n) {k h : ℝ}
    (hk : 0 ≤ k) (hh : 0 < h)
    (hf : Local (lattice Γ axis (fun _ => k) h) (c.seam axis) n) :
    0 ≤ pressure Γ axis (fun _ => k) h - pressure Γ' axis (fun _ => k) h ∧
    pressure Γ axis (fun _ => k) h - pressure Γ' axis (fun _ => k) h ≤ cost h n / (2*n) := by
  subst Γ'
  have hb := log_bounds _ hf hn hh (fun _ => rfl) (fun _ => hk)
  unfold pressure Graph.pressure
  rw [c.graph_Z,Graph.lifted_Z,c.volume,Nat.cast_mul,Nat.cast_ofNat]
  exact per_site Fintype.card_pos hn (cost_nonneg hn hh) hb


open TransferBridge (rect rect_period)
def cyl (m n : ℕ) [NeZero m] [NeZero n] [Fintype (Cubic ⧸ rect m n)]
    [DecidableEq (Cubic ⧸ rect m n)] (k h : ℝ) :=
  pressure (rect m n) axis (fun _ => k) h

variable {m n : ℕ} [NeZero m] [NeZero n]
  [Fintype (Cubic ⧸ rect m n)] [DecidableEq (Cubic ⧸ rect m n)]
  [Fintype (Cubic ⧸ rect (2*m) n)] [DecidableEq (Cubic ⧸ rect (2*m) n)]

theorem direct {k h : ℝ} (hk : 0 ≤ k) (hh : 0 < h) :
    0 ≤ cyl m n k h - cyl (2*m) n k h ∧
    cyl m n k h - cyl (2*m) n k h ≤ cost h m / (2*m) :=
  specific (along m n) along_kernel (NeZero.pos m) hk hh (cylinder_local _ _)
end FieldColor
#print axioms FieldColor.specific
#print axioms FieldColor.direct
