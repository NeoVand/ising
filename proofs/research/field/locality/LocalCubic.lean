import LocalLimit
import ChainGrid
import OverlapBulk
noncomputable section
namespace FieldParity.Local
open IsingCover IsingCover.Graph Finset Real Filter Topology IsingWind.Flat TilePressure
open WindingBand SpinOverlap
open scoped Classical

theorem infinite_mixing {U : Type*} [DecidableEq U] {h : ℝ} (hp : 0 ≤ h)
    {k : U → U → ℝ} (hk : ∀ u v, 0 ≤ k u v)
    {p : U → ℤ} (hs : ∀ x y, k x y ≠ 0 → p x ≤ p y + 1 ∧ p y ≤ p x + 1)
    {x y : U} {d : ℕ} (hd : p x + d ≤ p y) :
    0 ≤ C h k y x ∧ C h k y x ≤ 2 / (1 + cosh (2*h)^(d+1)) := by
  apply isClosed_Icc.mem_of_tendsto (limit_C h k hp hk y x)
  filter_upwards [eventually_ge_atTop ({x,y} : Finset U)] with Λ hL
  have hx : x ∈ Λ := hL (by simp)
  have hy : y ∈ Λ := hL (by simp)
  rw [same_box h k hy hx]
  exact spin_bound (boxNet h k Λ) (fun i => hk i.1.val i.2.val) hp (fun _ => le_rfl)
    (p:=fun v => p v.val) (fun i => hs _ _) hd

/-- Count each nearest-neighbor bond once, in the positive coordinate direction. -/
def cubicK (κ : ℝ) (u v : Cubic) : ℝ := if ∃ j, v = u + axis j then κ else 0

def point (t : ℕ) (u : Offset) : Cubic := ![(t:ℤ),u.1,u.2]
def taxicab (v : Cubic) : ℤ := |v 0| + |v 1| + |v 2|
def corr (κ h : ℝ) (t : ℕ) (u : Offset) := C h (cubicK κ) (point t u) 0
def speed (h : ℝ) := log (cosh (2*h)) / 2

theorem cubic_pos {κ : ℝ} (hk : 0 ≤ κ) (x y : Cubic) : 0 ≤ cubicK κ x y := by
  unfold cubicK
  split <;> simp [hk]

theorem cubic_step (κ : ℝ) (x y : Cubic) (he : cubicK κ x y ≠ 0) :
    taxicab x ≤ taxicab y + 1 ∧ taxicab y ≤ taxicab x + 1 := by
  have h : ∃ j, y = x + axis j := by
    by_contra hn
    simp [cubicK,hn] at he
  obtain ⟨i,rfl⟩ := h
  fin_cases i <;> norm_num [taxicab,axis] <;> simp only [abs_eq_max_neg] <;> omega

theorem speed_pos {h : ℝ} (hp : 0 < h) : 0 < speed h :=
  half_pos (log_pos (one_lt_cosh.mpr (by positivity)))

theorem physical_limit {κ h : ℝ} (hk : 0 ≤ κ) (hp : 0 ≤ h) (t : ℕ) (u : Offset) :
    Tendsto (CAt h (cubicK κ) (point t u) 0) atTop (𝓝 (corr κ h t u)) :=
  limit_C _ _ hp (cubic_pos hk) _ _

theorem physical_bound {κ h : ℝ} (hk : 0 ≤ κ) (hp : 0 ≤ h) (t : ℕ) (u : Offset) :
    0 ≤ corr κ h t u ∧
      corr κ h t u ≤ 2 / (1 + cosh (2*h)^(t + u.1.natAbs + u.2.natAbs + 1)) := by
  apply infinite_mixing hp (cubic_pos hk) (cubic_step κ)
  simp [taxicab,point]

/-- The spatial decay hypothesis of the analytic spin argument, with no
renewal, asymptotic, or thermodynamic-limit inputs. -/
theorem physical_decay {κ h : ℝ} (hk : 0 ≤ κ) (hp : 0 < h) :
    Bulk.Decay (speed h) 2 (corr κ h) := by
  refine ⟨speed_pos hp,by norm_num,?_⟩
  intro t u
  obtain ⟨hl,hu⟩ := physical_bound hk hp.le t u
  refine ⟨hl,hu.trans ?_⟩
  have ha := cosh_pos (2*h)
  have hd : u.1.natAbs + u.2.natAbs ≤ t + u.1.natAbs + u.2.natAbs + 1 := by omega
  have hm := pow_le_pow_right₀ (one_le_cosh (2*h)) hd
  apply (div_le_div_of_nonneg_left (by norm_num) (pow_pos ha _)
    (hm.trans (le_add_of_nonneg_left zero_le_one))).trans
  unfold Bulk.envelope Bulk.size speed
  rw [div_eq_mul_inv,neg_mul,exp_neg]
  apply le_of_eq
  congr 2
  rw [← exp_log (pow_pos ha (u.1.natAbs + u.2.natAbs)),log_pow]
  have hcast (i : ℤ) : (i.natAbs:ℝ) = |(i:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [Nat.cast_add,hcast,hcast]
  congr 1
  ring

end FieldParity.Local
#print axioms FieldParity.Local.infinite_mixing
#print axioms FieldParity.Local.cubic_step
#print axioms FieldParity.Local.physical_limit
#print axioms FieldParity.Local.physical_bound
#print axioms FieldParity.Local.physical_decay
