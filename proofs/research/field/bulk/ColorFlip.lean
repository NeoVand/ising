import ColorDouble
noncomputable section
open IsingCover IsingCover.Periodic IsingWind IsingWind.Flat TilePressure
open Real Finset Filter Topology
open scoped Classical
namespace FieldColor


def flip {V : Type*} : Equiv.Perm (Spin V) where
  toFun s i := !(s i)
  invFun s i := !(s i)
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp

theorem spin_flip (x : Bool) : spin (!x) = -spin x := by
  cases x <;> simp [spin]

theorem reflect (Γ : AddSubgroup Cubic) [Fintype (Cubic ⧸ Γ)] [DecidableEq (Cubic ⧸ Γ)]
    (k : Fin 3 → ℝ) (h : ℝ) :
    pressure Γ axis k h = pressure Γ axis k (-h) := by
  unfold pressure Graph.pressure Graph.Z
  rw [← Equiv.sum_comp flip (fun s => (Periodic.lattice Γ axis k (-h)).weight s)]
  congr 2
  refine sum_congr rfl fun s _ => ?_
  unfold Graph.weight
  congr 1
  · refine prod_congr rfl fun i _ => ?_
    change field h (s i) = field (-h) (!(s i))
    simp [field,spin_flip]
  · refine prod_congr rfl fun e _ => ?_
    simp [Periodic.lattice,interaction,flip,spin_flip]

theorem abs_step (Δ : AddSubgroup Cubic) [Δ.FiniteIndex]
    [∀ m, Fintype (Cubic ⧸ family Δ m)] [∀ m, DecidableEq (Cubic ⧸ family Δ m)]
    {k : Fin 3 → ℝ} {h : ℝ} {n : ℕ} (hn : 0 < n) (hk : ∀ j, 0 ≤ k j) (hh : h ≠ 0) :
    0 ≤ pressure (family Δ n) axis k h - pressure (family Δ (2*n)) axis k h ∧
    pressure (family Δ n) axis k h - pressure (family Δ (2*n)) axis k h ≤
      3 * cost |h| n / (2*n) := by
  rcases hh.lt_or_gt with ha|ha
  · rw [reflect _ _ h,reflect (family Δ (2*n)) _ h,abs_of_neg ha]
    exact doubling Δ hn hk (neg_pos.mpr ha)
  · rw [abs_of_pos ha]
    exact doubling Δ hn hk ha
end FieldColor
#print axioms FieldColor.spin_flip
#print axioms FieldColor.reflect
#print axioms FieldColor.abs_step
