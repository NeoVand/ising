import TransferPeriod
import ChainConvergence

/-! A common thermodynamic limit for the cube, long and wide transfer traces. -/
open IsingWind IsingWind.Flat IsingShort Filter Topology
open scoped Classical
noncomputable section
namespace TransferBridge

def base (k h : ℝ) (n : ℕ) : ℝ :=
  if hn : n = 0 then 0 else
    letI : NeZero n := ⟨hn⟩
    Spin.cubePressure n k h

def first (k h : ℝ) (n : ℕ) : ℝ :=
  if hn : n = 0 then 0 else
    letI : NeZero n := ⟨hn⟩
    longPressure n k h

def second (k h : ℝ) (n : ℕ) : ℝ :=
  if hn : n = 0 then 0 else
    letI : NeZero (2*n) := ⟨by omega⟩
    Real.log (Spin.periodicZ (Spin.step (Spin.square (2*n)) k h) n) / (4*(n:ℝ)^3)

theorem common_limit (k h : ℝ) :
    ∃ P : ℝ, Tendsto (base k h) atTop (𝓝 P) ∧
      Tendsto (first k h) atTop (𝓝 P) ∧ Tendsto (second k h) atTop (𝓝 P) ∧
      ∀ (Δ : AddSubgroup Cubic) [Δ.FiniteIndex]
        [∀ n, Fintype (Cubic ⧸ family Δ n)] [∀ n, DecidableEq (Cubic ⧸ family Δ n)],
        Tendsto (fun n => pressure (family Δ n) axis (fun _ => k) h) atTop (𝓝 P) := by
  obtain ⟨P,hP⟩ := TilePressure.bulk_pressure k h
  let : ∀ n, Fintype (Cubic ⧸ family ⊤ n) := vertices ⊤
  let : ∀ n, Fintype (Cubic ⧸ family (rect 2 1) n) := vertices (rect 2 1)
  let : ∀ n, Fintype (Cubic ⧸ family (rect 1 2) n) := vertices (rect 1 2)
  refine ⟨P,(hP ⊤).congr' ?_,(hP (rect 2 1)).congr' ?_,(hP (rect 1 2)).congr' ?_,hP⟩
  · filter_upwards [eventually_ge_atTop 3] with n hn
    let : NeZero n := ⟨by omega⟩
    simp only [base,NeZero.ne n,↓reduceDIte]
    exact cube k h hn
  · filter_upwards [eventually_ge_atTop 3] with n hn
    let : NeZero n := ⟨by omega⟩
    simp only [first,NeZero.ne n,↓reduceDIte]
    exact long k h hn
  · filter_upwards [eventually_ge_atTop 3] with n hn
    let : NeZero n := ⟨by omega⟩
    simp only [second,NeZero.ne n,↓reduceDIte]
    exact wide k h hn

theorem convergence (k h : ℝ) : ∃ P : ℝ, Tendsto (base k h) atTop (𝓝 P) := by
  obtain ⟨P,hP,_⟩ := common_limit k h
  exact ⟨P,hP⟩

end TransferBridge
#print axioms TransferBridge.common_limit
#print axioms TransferBridge.convergence
