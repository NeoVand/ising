import ColorReal
import ColorLatticeLee
noncomputable section
open IsingCover IsingCover.Periodic IsingWind IsingWind.Flat TilePressure
open Real Finset Filter Topology
open scoped Classical
namespace FieldColor


theorem sharpen {K : ℝ} {p r : ℝ → ℝ} {n : ℕ} (hn : 0 < n)
    (hp : series K p) (hr : series K r)
    (hd : ∀ h : ℝ, 0 < h → 0 ≤ p h-r h ∧ p h-r h ≤ cost h n / (2*n))
    {h : ℝ} (hh : 0 < h) :
    p h-r h ≤ 2*(exp (-2*h))^n / (1-exp (-2*h)) := by
  obtain ⟨a,ha,ea⟩ := hp
  obtain ⟨b,hb,eb⟩ := hr
  have hs (j : ℕ) : |b j-a j| ≤ 2 := (abs_sub _ _).trans (by linarith [ha j,hb j])
  apply boost (p:=fun u => p u-r u) hn hs _ hd hh
  intro u hu
  have hx := exp_lt_one_iff.mpr (show -2*u < 0 by linarith)
  have sa := ColorTail.summable (a:=a) (fun j => by linarith [ha j]) (exp_pos _) hx
  have sb := ColorTail.summable (a:=b) (fun j => by linarith [hb j]) (exp_pos _) hx
  simp_rw [sub_mul]
  rw [ea u hu,eb u hu,sb.tsum_sub sa]
  ring


open TransferBridge (rect rect_period)
variable {m n : ℕ} [NeZero m] [NeZero n]

theorem cylinder {k h : ℝ} (hk : 0 ≤ k) (hh : h ≠ 0) (hn : 3 ≤ n) :
    log (Spin.periodicZ (Spin.step (Spin.square n) k h) m) / ((m:ℝ)*n^2) -
    log (Spin.periodicZ (Spin.step (Spin.square n) k h) (2*m)) / (2*m*n^2) ≤
      2*(exp (-2*|h|))^m / (1-exp (-2*|h|)) := by
  let : Fintype (Cubic ⧸ rect m n) := AddSubgroup.fintypeQuotientOfFiniteIndex
  let : Fintype (Cubic ⧸ rect (2*m) n) := AddSubgroup.fintypeQuotientOfFiniteIndex
  have hs := sharpen (NeZero.pos m) (lattice_series (rect m n) hk) (lattice_series (rect (2*m) n) hk)
    (fun _ hu => direct hk hu) (abs_pos.mpr hh)
  have he (Γ : AddSubgroup Cubic) [Fintype (Cubic ⧸ Γ)] [DecidableEq (Cubic ⧸ Γ)] :
      pressure Γ axis (fun _ => k) |h| = pressure Γ axis (fun _ => k) h := by
    rcases hh.lt_or_gt with ha|ha
    · rw [abs_of_neg ha]; exact (reflect _ _ _).symm
    · rw [abs_of_pos ha]
  rw [he,he] at hs
  have hb := TransferBridge.box_pressure k h (rect_period (2*m) n) hn
  rw [Nat.cast_mul,Nat.cast_ofNat] at hb
  rw [← hb,← TransferBridge.box_pressure k h (rect_period m n) hn]
  exact hs
end FieldColor
#print axioms FieldColor.sharpen
#print axioms FieldColor.cylinder
