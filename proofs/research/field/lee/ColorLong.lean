import ColorOptimalTrace

/-! Compare t and 2^j t with a single expansion in the fugacity. The
length-dependent constant in the elementary estimate is immaterial. -/
noncomputable section
open IsingCover IsingCover.Periodic IsingWind IsingWind.Flat TilePressure
open Real Finset Filter Topology
open scoped Classical
namespace FieldColor
open TransferBridge (rect rect_period)
open Spin WindingBand IsingBand
variable {n : ℕ} [NeZero n] {k h l : ℝ} {e : WindingBand.Grid n} {S : Spectrum n}

def column (n : ℕ) [NeZero n] (t : ℕ) (k h : ℝ) :=
  log (periodicZ (Mat n k h) t) / ((t:ℝ)*n^2)

theorem column_expansion (hk : 0 ≤ k) (hn : 3 ≤ n) {t : ℕ} (ht : 0 < t) :
    sharpSeries (3*k) (column n t k) := by
  let : NeZero t := ⟨ht.ne'⟩
  let : Fintype (Cubic ⧸ rect t n) := AddSubgroup.fintypeQuotientOfFiniteIndex
  have he : column n t k = fun u => pressure (rect t n) axis (fun _ => k) u :=
    funext fun u => (TransferBridge.box_pressure k u (rect_period t n) hn).symm
  rw [he]
  exact sharp_lattice _ hk

theorem column_reflect (k h : ℝ) (hn : 3 ≤ n) {t : ℕ} (ht : 0 < t) :
    column n t k |h| = column n t k h := by
  let : NeZero t := ⟨ht.ne'⟩
  let : Fintype (Cubic ⧸ rect t n) := AddSubgroup.fintypeQuotientOfFiniteIndex
  have ha := absolute_field (rect t n) (fun _ => k) h
  rw [show TilePressure.axis = TransferBridge.axis by rfl,
    TransferBridge.box_pressure k _ (rect_period t n) hn,
    TransferBridge.box_pressure k _ (rect_period t n) hn] at ha
  exact ha

theorem column_cost (hk : 0 ≤ k) (hh : 0 < h) (hn : 3 ≤ n) {t : ℕ} (ht : 0 < t) :
    |column n t k h - column n (2*t) k h| ≤ cost h t := by
  let : NeZero t := ⟨ht.ne'⟩
  let : Fintype (Cubic ⧸ rect t n) := AddSubgroup.fintypeQuotientOfFiniteIndex
  let : Fintype (Cubic ⧸ rect (2*t) n) := AddSubgroup.fintypeQuotientOfFiniteIndex
  obtain ⟨hp,hb⟩ := direct (m:=t) (n:=n) hk hh
  have hc : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have he := (abs_of_nonneg hp).trans_le (hb.trans (div_le_self (cost_nonneg ht hh)
    (by linarith : 1 ≤ 2*(t:ℝ))))
  unfold cyl at he
  rw [show TilePressure.axis = TransferBridge.axis by rfl,
    TransferBridge.box_pressure k _ (rect_period t n) hn,
    TransferBridge.box_pressure k _ (rect_period (2*t) n) hn] at he
  exact he

theorem column_walk (hk : 0 ≤ k) (hh : 0 < h) (hn : 3 ≤ n) {t : ℕ} (ht : 0 < t)
    (j : ℕ) : |column n t k h - column n (t*2^j) k h| ≤ j * cost h t := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs := (column_cost hk hh hn (by positivity : 0 < t*2^j)).trans
      (cost_mono hh ht (Nat.le_mul_of_pos_right _ (by positivity)))
    rw [show t*2^(j+1) = 2*(t*2^j) by rw [pow_succ]; ring,Nat.cast_succ,
      add_mul,one_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add ih hs)

theorem long_cylinder (hk : 0 ≤ k) (hh : h ≠ 0) (hn : 3 ≤ n) {t : ℕ} (ht : 0 < t)
    (j : ℕ) : column n t k h - column n (t*2^j) k h ≤
      2*exp (-2*|h|)^t / (t*(1-exp (-2*|h|))) := by
  have ht' : 0 < t*2^j := by positivity
  have he := sharp_difference ht (column_expansion hk hn ht) (column_expansion hk hn ht')
    (fun _ hu => column_walk hk hu hn ht j) (abs_pos.mpr hh)
  rw [column_reflect _ _ hn ht,column_reflect _ _ hn ht'] at he
  exact (le_abs_self _).trans he

theorem column_trace (D : Data k h e l S) {t : ℕ} (ht : 0 < t) :
    column n t k h = log l / (n:ℝ)^2 + log (1+S.trace t) / (t*n^2) := by
  have hs := S.trace_nonneg t
  rw [column,D.Z,log_mul (pow_pos D.pos _).ne' (by positivity),log_pow,add_div]
  congr 1
  field_simp

theorem dyadic_trace (D : Data k h e l S) (t j : ℕ) : S.trace (t*2^j) ≤ S.trace t := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show t*2^(j+1) = 2*(t*2^j) by rw [pow_succ]; ring]
    exact (D.trace_doubling _).trans ih

theorem column_limit (D : Data k h e l S) {t : ℕ} (ht : 0 < t) :
    Tendsto (fun j : ℕ => column n (t*2^j) k h) atTop (𝓝 (log l / (n:ℝ)^2)) := by
  have hp : Tendsto (fun j : ℕ => (t : ℝ)*2^j*n^2) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop
      (by positivity : (0:ℝ) < t)).atTop_mul_const (pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) 2)
  have hu := tendsto_const_nhds (x:=log (1+S.trace t)) |>.div_atTop hp
  have he : Tendsto (fun j : ℕ => log (1+S.trace (t*2^j)) / (↑(t*2^j:ℕ)*(n:ℝ)^2))
      atTop (𝓝 0) := by
    refine squeeze_zero ?_ ?_ hu
    · intro j
      exact div_nonneg (log_nonneg (by linarith [S.trace_nonneg (t*2^j)])) (by positivity)
    · intro j
      push_cast
      have hs := S.trace_nonneg (t*2^j)
      exact div_le_div_of_nonneg_right (log_le_log (by positivity)
        (add_le_add_right (dyadic_trace D t j) 1)) (by positivity)
  have hv := he.const_add (log l / (n:ℝ)^2)
  rw [add_zero] at hv
  exact hv.congr' (Eventually.of_forall fun j =>
    (column_trace D (by positivity : 0 < t*2^j)).symm)

theorem long_log_trace (hk : 0 ≤ k) (hh : h ≠ 0) (hn : 3 ≤ n) (D : Data k h e l S)
    {t : ℕ} (ht : 0 < t) :
    log (1+S.trace t) ≤ 2*(n:ℝ)^2*exp (-2*|h|)^t/(1-exp (-2*|h|)) := by
  have hb := le_of_tendsto ((column_limit D ht).const_sub (column n t k h))
    (Eventually.of_forall (long_cylinder hk hh hn ht))
  rw [column_trace D ht,add_sub_cancel_left,div_le_iff₀ (by positivity)] at hb
  refine hb.trans_eq ?_
  rw [div_eq_mul_inv,mul_inv,div_eq_mul_inv]
  field_simp

end FieldColor
#print axioms FieldColor.long_cylinder
#print axioms FieldColor.column_limit
#print axioms FieldColor.long_log_trace
