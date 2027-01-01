import ZeroSharp
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open WindingBand IsingBand
open TilePressure (axis)
variable {κ a : ℝ}

def axial (hk : 0 < κ) := lengthRate hk (le_refl 0) (axis 0)

theorem axial_nonneg (hk : 0 < κ) : 0 ≤ axial hk := by
  have h := rate_triangle hk le_rfl (axis 0) (-(axis 0))
  rw [add_neg_cancel,rate_zero,rate_neg] at h
  unfold axial
  linarith

/-- A single finite correlation beats any proposed faster rate. -/
theorem trial (hk : 0 < κ) (ha : axial hk < a) :
    ∃ d R : ℕ, 0 < d ∧ d ≤ R ∧ exp (-a)^d <
      momentAt 0 (cubicK κ) (pair (d • axis 0) 0) (cube R) := by
  have ht := (inverse_length hk le_rfl (axis 0)).eventually (gt_mem_nhds ha)
  obtain ⟨d,hd,h⟩ := ((eventually_gt_atTop (0:ℕ)).and ht).exists
  let x := d • axis 0
  have hp : 0 < C 0 (cubicK κ) x 0 := (physicalCorrelation hk le_rfl).pos x
  have hu : exp (-a)^d < C 0 (cubicK κ) x 0 := by
    rw [←exp_nat_mul,←lt_log_iff_exp_lt hp]
    change -log (C 0 (cubicK κ) x 0) / d < a at h
    rw [div_lt_iff₀ (by exact_mod_cast hd : 0 < (d:ℝ))] at h
    linarith
  rw [C,singleton_vanishes hk.le,zero_mul,sub_zero] at hu
  have hL := (limit 0 (cubicK κ) le_rfl (cubic_pos hk.le) (pair x 0)).comp cube_exhausts
  obtain ⟨R,hR,hf⟩ := ((eventually_ge_atTop d).and (hL.eventually (lt_mem_nhds hu))).exists
  exact ⟨d,R,hd,hR,hf⟩

theorem expense {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : drop x y ≤ 2*x := by
  rw [drop,sub_le_comm,le_div_iff₀ (by positivity)]
  nlinarith [pow_nonneg hx 3]

theorem cylinder {n : ℕ} [NeZero n] {e : Grid n} {l : ℝ} {S : Spectrum n}
    (D : Data κ 0 e l S) (h : ∀ i ∈ S.modes, S.val i ≤ exp (-a)) (t : ℕ) :
    WindingBand.deficit κ 0 t (0 : Mom n) ≤ 2*S.modes.card * (exp (-a))^t := by
  rw [D.at_zero,mul_assoc]
  apply (expense (S.trace_nonneg _) (S.trace_nonneg _)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa [Spectrum.trace] using (sum_le_sum (s:=S.modes) (fun i hi =>
    pow_le_pow_left₀ (S.nonneg i hi) (h i hi) t))

/-- A segment in one finite cube bounds the leading eigenvalue ratio
from below on every section that contains the cube. -/
theorem obstruction {n : ℕ} [NeZero n] {e : Grid n} {l : ℝ} {S : Spectrum n}
    (D : Data κ 0 e l S) {d : ℕ} {u : ℝ} (hu : exp (-a)^d < u)
    (hs : ∀ᶠ k : ℕ in atTop, u^(2*k) ≤ 8 * WindingBand.deficit κ 0 (2*(d*k)) (0:Mom n)) :
    ∃ i ∈ S.modes, exp (-a) < S.val i := by
  by_contra! h
  have hlt : (exp (-a)^d)^2 < u^2 := pow_lt_pow_left₀ hu (by positivity) (by norm_num)
  apply hlt.not_ge
  apply root_test (K:=8*(2*S.modes.card)) (by positivity)
  filter_upwards [hs] with k hk
  rw [←pow_mul]
  apply hk.trans
  apply (mul_le_mul_of_nonneg_left (cylinder D h (2*(d*k))) (by norm_num : (0:ℝ) ≤ 8)).trans_eq
  rw [←mul_assoc,←pow_mul,←pow_mul]
  ring_nf

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.axial_nonneg
#print axioms FieldParity.Local.Zero.trial
#print axioms FieldParity.Local.Zero.expense
#print axioms FieldParity.Local.Zero.cylinder
#print axioms FieldParity.Local.Zero.obstruction
