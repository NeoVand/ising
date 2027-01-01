import ColorLong

/-! The square Perron pressure by itself gives a one-sided enclosure for
the bulk pressure. The two side lengths need no common divisor. -/
noncomputable section
open IsingCover IsingCover.Periodic IsingWind IsingWind.Flat TilePressure
open Real Finset Filter Topology
open scoped Classical
namespace FieldColor
open TransferBridge (rect rect_period)
open Spin WindingBand IsingBand

def width (h : ℝ) (m : ℕ) := 2*exp (-2*|h|)^m / (m*(1-exp (-2*|h|)))

variable {n : ℕ} [NeZero n] {k h l : ℝ} {e : WindingBand.Grid n} {S : Spectrum n}

theorem scaled_column (hk : 0 ≤ k) (hh : h ≠ 0) (hn : 3 ≤ n) (j : ℕ) :
    0 ≤ column n (n*2^j) k h - FieldTower.bulk k h ∧
    column n (n*2^j) k h - FieldTower.bulk k h ≤ width h n := by
  let Δ := rect (2^j) 1
  let : ∀ m, Fintype (Cubic ⧸ family Δ m) := vertices Δ
  have hp := sharp_bulk Δ hk hh (by omega : 0 < n)
  have hg := TransferBridge.scaled (rect_period (2^j) 1) (by omega : 0 < n)
  rw [one_mul,Nat.mul_comm (2^j) n] at hg
  have he : pressure (family Δ n) axis (fun _ => k) h = column n (n*2^j) k h :=
    TransferBridge.box_pressure k h hg hn
  rw [he] at hp
  exact hp

theorem perron_bulk (hk : 0 ≤ k) (hh : h ≠ 0) (hn : 3 ≤ n) (D : Data k h e l S) :
    0 ≤ cylinderPressure n l - FieldTower.bulk k h ∧
    cylinderPressure n l - FieldTower.bulk k h ≤ width h n := by
  have hp := (column_limit D (by omega : 0 < n)).sub_const (FieldTower.bulk k h)
  exact ⟨ge_of_tendsto hp (Eventually.of_forall fun j => (scaled_column hk hh hn j).1),
    le_of_tendsto hp (Eventually.of_forall fun j => (scaled_column hk hh hn j).2)⟩

theorem column_perron (hk : 0 ≤ k) (hh : h ≠ 0) (hn : 3 ≤ n) (D : Data k h e l S)
    {t : ℕ} (ht : 0 < t) :
    0 ≤ column n t k h - cylinderPressure n l ∧
    column n t k h - cylinderPressure n l ≤ width h t := by
  have hp := column_limit D ht
  refine ⟨?_,le_of_tendsto (hp.const_sub _) (Eventually.of_forall (long_cylinder hk hh hn ht))⟩
  rw [column_trace D ht,cylinderPressure,add_sub_cancel_left]
  exact div_nonneg (log_nonneg (by linarith [S.trace_nonneg t])) (by positivity)

theorem rectangular_bulk (hk : 0 < k) (hh : h ≠ 0) (hn : 3 ≤ n)
    {t : ℕ} (ht : 0 < t) :
    0 ≤ column n t k h - FieldTower.bulk k h ∧
    column n t k h - FieldTower.bulk k h ≤ width h n + width h t := by
  obtain ⟨l,S,D⟩ := data_exists hn hk h (physicalGrid n)
  obtain ⟨ha,hb⟩ := perron_bulk hk.le hh hn D
  obtain ⟨hc,hd⟩ := column_perron hk.le hh hn D ht
  exact ⟨by linarith only [ha,hc],by linarith only [hb,hd]⟩

/-- Simultaneous finite-width conclusions at every nonzero field. -/
theorem section_bounds (hk : 0 < k) (hh : h ≠ 0) (hn : 3 ≤ n) :
    ∃ l S, Data k h (physicalGrid n) l S ∧
      (∀ i ∈ S.modes, S.val i ≤ exp (-2*|h|)) ∧
      (0 ≤ cylinderPressure n l - FieldTower.bulk k h ∧
        cylinderPressure n l - FieldTower.bulk k h ≤ width h n) ∧
      ∀ t : ℕ, 0 < t → log (1+S.trace t) ≤
        2*(n:ℝ)^2*exp (-2*|h|)^t/(1-exp (-2*|h|)) := by
  obtain ⟨l,S,D,hg⟩ := finite_gap hk hh hn (physicalGrid n)
  exact ⟨l,S,D,hg,perron_bulk hk.le hh hn D,fun _ ht => long_log_trace hk.le hh hn D ht⟩

end FieldColor
#print axioms FieldColor.perron_bulk
#print axioms FieldColor.column_perron
#print axioms FieldColor.rectangular_bulk
#print axioms FieldColor.section_bounds
