import LocalSurface
import Tower
noncomputable section
namespace FieldParity.Local
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open WindingBand SpinOverlap
open scoped Classical
open IsingBand

theorem outside_square {r : ℕ} {u : Offset} (hu : u ∉ square r) : (r:ℝ) ≤ Bulk.size u := by
  have he : (r:ℤ) ≤ |u.1| + |u.2| := by
    simp only [square,mem_product,mem_Icc] at hu
    simp only [abs_eq_max_neg]
    omega
  unfold Bulk.size
  exact_mod_cast he

def major (h : ℝ) := ∑' u, Bulk.envelope (speed h) 2 u

theorem truncation {κ h : ℝ} (hk : 0 ≤ κ) (hp : 0 < h) (z : Plane) (t r : ℕ) :
    |Bulk.fourier (corr κ h) t z - ∑ u ∈ square r, Bulk.term (corr κ h) t u z| ≤
      major h * rate (speed h) r := by
  have H := physical_decay hk hp
  have hs := Bulk.summable H.rate 2
  have hsum := (H.hs t z).hasSum
  apply le_of_tendsto (hsum.sub_const _).abs
  filter_upwards [eventually_ge_atTop (square r)] with S hS
  change |∑ u ∈ S, Bulk.term (corr κ h) t u z - ∑ u ∈ square r, Bulk.term (corr κ h) t u z| ≤ _
  rw [← sum_sdiff_eq_sub hS]
  apply (abs_sum_le_sum_abs _ _).trans
  have hb : ∑ u ∈ S \ square r, Bulk.envelope (speed h) 2 u ≤ major h :=
    hs.sum_le_tsum _ (fun _ _ => by unfold Bulk.envelope; positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (rate_pos _ _).le)
  rw [sum_mul]
  apply sum_le_sum
  intro u hu
  apply ((H.real_bound t u z).trans (H.bounds t u).2).trans
  unfold Bulk.envelope rate
  have hx := mul_le_mul_of_nonneg_left (outside_square (mem_sdiff.mp hu).2) H.rate.le
  rw [mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)

def finiteF (κ h : ℝ) (r t : ℕ) (z : Plane) :=
  ∑ u ∈ square r, CAt h (cubicK κ) (point t u) 0 (cube (2*r)) * cos (Bulk.angle z u)

def err (h : ℝ) (r : ℕ) :=
  major h * rate (speed h) r +
    ((square r).card:ℝ) * (2 * ((sides (2*r)).card * cost h r))

theorem fourier_error {κ h : ℝ} (hk : 0 ≤ κ) (hp : 0 < h) (z : Plane) {t r : ℕ} (ht : t ≤ r) :
    |Bulk.fourier (corr κ h) t z - finiteF κ h r t z| ≤ err h r := by
  apply (abs_sub_le _ (∑ u ∈ square r, Bulk.term (corr κ h) t u z) _).trans
  apply add_le_add (truncation hk hp z t r)
  rw [finiteF,← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro u hu
  have hx : radius (point t u) + r ≤ (2*r:ℕ) := by
    simp only [square,mem_product,mem_Icc] at hu
    norm_num [radius,point,abs_eq_max_neg]
    omega
  have hy : radius 0 + r ≤ (2*r:ℕ) := by simp [radius]; omega
  rw [Bulk.term,← sub_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
    (covariance_error hk hp.le hx hy)

end FieldParity.Local
#print axioms FieldParity.Local.truncation
#print axioms FieldParity.Local.fourier_error
