import ColorOptimalBulk

/-! Finite cylinders. One comparison gives a factor four in the
logarithmic trace bound. A single comparison across many doublings will
remove a further factor of two. -/
noncomputable section
open IsingCover IsingCover.Periodic IsingWind IsingWind.Flat TilePressure
open Real Finset Filter Topology
open scoped Classical
namespace FieldColor
open TransferBridge (rect rect_period)
open Spin WindingBand IsingBand

variable {n m : ℕ} [NeZero n] [NeZero m] {k h l : ℝ} {e : WindingBand.Grid n}
  {S : Spectrum n}

theorem sharp_cylinder (hk : 0 ≤ k) (hh : h ≠ 0) (hn : 3 ≤ n) :
    log (periodicZ (Spin.step (square n) k h) m) / ((m:ℝ)*n^2) -
    log (periodicZ (Spin.step (square n) k h) (2*m)) / (2*m*n^2) ≤
      2*exp (-2*|h|)^m / (m*(1-exp (-2*|h|))) := by
  let : Fintype (Cubic ⧸ rect m n) := AddSubgroup.fintypeQuotientOfFiniteIndex
  let : Fintype (Cubic ⧸ rect (2*m) n) := AddSubgroup.fintypeQuotientOfFiniteIndex
  have hd (u : ℝ) (hu : 0 < u) : |cyl m n k u - cyl (2*m) n k u| ≤
      (1/(2*m))*cost u m := by
    obtain ⟨hp,he⟩ := direct (m:=m) (n:=n) hk hu
    rw [abs_of_nonneg hp,div_mul_eq_mul_div,one_mul]
    exact he
  have hs := sharp_difference (NeZero.pos m) (sharp_lattice (rect m n) hk)
    (sharp_lattice (rect (2*m) n) hk) hd (abs_pos.mpr hh)
  rw [absolute_field,absolute_field] at hs
  have hb := TransferBridge.box_pressure k h (rect_period (2*m) n) hn
  rw [Nat.cast_mul,Nat.cast_ofNat] at hb
  rw [←hb,←TransferBridge.box_pressure k h (rect_period m n) hn]
  exact (le_abs_self _).trans hs

theorem sharp_log_trace (hk : 0 ≤ k) (hh : h ≠ 0) (hn : 3 ≤ n) (D : Data k h e l S)
    {t : ℕ} (ht : 0 < t) :
    log (1+S.trace t) ≤ 4*(n:ℝ)^2*exp (-2*|h|)^t/(1-exp (-2*|h|)) := by
  let : NeZero t := ⟨ht.ne'⟩
  have hd := sharp_cylinder (m:=t) hk hh hn
  change log (periodicZ (Mat n k h) t) / ((t:ℝ)*n^2) -
    log (periodicZ (Mat n k h) (2*t)) / (2*t*n^2) ≤ _ at hd
  rw [D.Z,D.Z] at hd
  refine (ratio_log ht (by positivity) D.pos (S.trace_nonneg _) (S.trace_nonneg _)
    (D.trace_doubling t) hd).trans_eq ?_
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  rw [div_eq_mul_inv,mul_inv,div_eq_mul_inv]
  field_simp
  ring

end FieldColor
#print axioms FieldColor.sharp_cylinder
#print axioms FieldColor.sharp_log_trace
