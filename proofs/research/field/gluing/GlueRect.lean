import GlueAxes
import GlueStack

/-! Rectangular pressure drops identified with the two physical
seams, by permuting the axes and doubling the shorter direction. -/
noncomputable section
namespace FieldGlue.Box
open Real Finset IsingCover WindingBand
variable {t n : ℕ} [NeZero t] [NeZero n]

theorem plain_pos {t r s : ℕ} [NeZero t] [NeZero r] [NeZero s] (k h : ℝ) :
    0 < plain t r s k h := Graph.Z_pos _

theorem periodic (hn : 3 ≤ n) (k h : ℝ) :
    plain t n n k h = Spin.periodicZ (Spin.step (Spin.square n) k h) t := by
  rw [plain,shift_Z hn,unshifted]
  rfl

theorem flux_log {P Q U : ℝ} (hp : 0 < P) (hq : 0 < Q) (hu : 0 < U) :
    1-Q/P^2 = FieldTower.flux U (log P/U) (log Q/(2*U)) := by
  rw [FieldTower.flux,show -(2*U*(log P/U-log Q/(2*U))) = log Q - 2*log P by
    field_simp;ring,exp_sub,two_mul,exp_add,exp_log hq,exp_log hp,sq]

omit [NeZero t] in
theorem first (hn : 3 ≤ n) (k h : ℝ) :
    1 - (lattice n (0 : Plane n (2*n)) k h).coverZ (cut n n (2*n)) /
      (lattice n (0 : Plane n (2*n)) k h).Z^2 =
    FieldTower.flux (2*(n:ℝ)^3) (FieldTower.first k h n) (FieldTower.second k h n) := by
  rw [cover_eq,add_zero]
  change 1-plain (2*n) n (2*n) k h/(plain n n (2*n) k h)^2 = _
  rw [axes01 (t := 2*n) (r := n) (s := 2*n),axes02 (t := n) (r := n) (s := 2*n)]
  rw [flux_log (U := 2*(n:ℝ)^3) (plain_pos _ _) (plain_pos _ _) (by positivity)]
  have h2 : 3 ≤ 2*n := by omega
  rw [periodic hn,periodic h2]
  simp only [FieldTower.first,FieldTower.second,TransferBridge.first,TransferBridge.second,
    IsingShort.longPressure,NeZero.ne n,↓reduceDIte]
  rw [← mul_assoc (2:ℝ) 2,show (2:ℝ)*2=4 by norm_num]

omit [NeZero t] in
theorem second (hn : 3 ≤ n) (k h : ℝ) :
    1 - (lattice n (0 : Plane (2*n) (2*n)) k h).coverZ (cut n (2*n) (2*n)) /
      (lattice n (0 : Plane (2*n) (2*n)) k h).Z^2 =
    FieldTower.flux (4*(n:ℝ)^3) (FieldTower.second k h n) (FieldTower.base k h (2*n)) := by
  rw [cover_eq,add_zero]
  change 1-plain (2*n) (2*n) (2*n) k h/(plain n (2*n) (2*n) k h)^2 = _
  rw [flux_log (U := 4*(n:ℝ)^3) (plain_pos _ _) (plain_pos _ _) (by positivity)]
  have h2 : 3 ≤ 2*n := by omega
  rw [periodic h2,periodic h2]
  simp only [FieldTower.base,FieldTower.second,TransferBridge.base,TransferBridge.second,
    Spin.cubePressure,NeZero.ne n,NeZero.ne (2*n),↓reduceDIte]
  rw [show (2:ℝ)*(4*(n:ℝ)^3) = ((↑(2*n):ℝ))^3 by push_cast;ring]

end FieldGlue.Box
#print axioms FieldGlue.Box.plain_pos
#print axioms FieldGlue.Box.periodic
#print axioms FieldGlue.Box.flux_log
#print axioms FieldGlue.Box.first
#print axioms FieldGlue.Box.second

