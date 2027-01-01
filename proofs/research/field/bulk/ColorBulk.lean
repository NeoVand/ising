import ColorSeries
import FieldEstimator
noncomputable section
open IsingCover IsingCover.Periodic IsingWind IsingWind.Flat TilePressure
open Real Finset Filter Topology
open scoped Classical
namespace FieldColor


theorem dyadic {k : Fin 3 → ℝ} {h P : ℝ} (Δ : AddSubgroup Cubic) [Δ.FiniteIndex]
    [∀ m, Fintype (Cubic ⧸ family Δ m)] [∀ m, DecidableEq (Cubic ⧸ family Δ m)]
    (hk : ∀ j, 0 ≤ k j) (hh : h ≠ 0)
    (hp : Tendsto (fun m => pressure (family Δ m) axis k h) atTop (𝓝 P))
    {n : ℕ} (hn : 0 < n) :
    0 ≤ pressure (family Δ n) axis k h - P ∧
    pressure (family Δ n) axis k h - P ≤ ∑' j, terms |h| n j ∧
    ∑' j, terms |h| n j ≤ 3*cost |h| n/n := by
  have hi : Tendsto (fun j : ℕ => n*2^j) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
    exact fun j => Nat.le_mul_of_pos_left _ hn
  obtain ⟨hs,hc⟩ := control (abs_pos.mpr hh) hn
  let p := fun m => pressure (family Δ m) axis k h
  have ht : Tendsto p atTop (𝓝 P) := hp
  have H := telescope (ht.comp hi) hs (fun i => by
    simp only [Function.comp_apply,show n*2^(i+1) = 2*(n*2^i) by rw [pow_succ]; ring]
    exact abs_step Δ (by positivity : 0 < n*2^i) hk hh)
  simp only [Function.comp_apply,pow_zero,mul_one] at H
  exact ⟨H.1,H.2,hc⟩

/-- Uniform finite error for every period lattice. Both the partition
sum at scale n and its limiting reference are defined from spin weights. -/
theorem bulk (Δ : AddSubgroup Cubic) [Δ.FiniteIndex]
    [∀ m, Fintype (Cubic ⧸ family Δ m)] [∀ m, DecidableEq (Cubic ⧸ family Δ m)]
    {k h : ℝ} (hk : 0 ≤ k) (hh : h ≠ 0) {n : ℕ} (hn : 0 < n) :
    0 ≤ pressure (family Δ n) axis (fun _ => k) h - FieldTower.bulk k h ∧
    pressure (family Δ n) axis (fun _ => k) h - FieldTower.bulk k h ≤ ∑' j, terms |h| n j ∧
    ∑' j, terms |h| n j ≤ 3*cost |h| n/n := by
  obtain ⟨P,hb,_,_,hp⟩ := TransferBridge.common_limit k h
  have he := tendsto_nhds_unique hb (FieldTower.converges k h)
  exact dyadic Δ (fun _ => hk) hh (he ▸ hp Δ) hn

theorem cube {n : ℕ} [NeZero n] {k h : ℝ} (hk : 0 ≤ k) (hh : h ≠ 0) (hn : 3 ≤ n) :
    0 ≤ Spin.cubePressure n k h - FieldTower.bulk k h ∧
    Spin.cubePressure n k h - FieldTower.bulk k h ≤ 3*cost |h| n/n := by
  let : ∀ n, Fintype (Cubic ⧸ family ⊤ n) := vertices ⊤
  obtain ⟨ha,hb,hc⟩ := bulk ⊤ hk hh (by omega : 0 < n)
  have he : pressure (family ⊤ n) axis (fun _ => k) h = Spin.cubePressure n k h :=
    TransferBridge.cube k h hn
  rw [he] at ha hb
  exact ⟨ha,hb.trans hc⟩

end FieldColor
#print axioms FieldColor.dyadic
#print axioms FieldColor.bulk
#print axioms FieldColor.cube
