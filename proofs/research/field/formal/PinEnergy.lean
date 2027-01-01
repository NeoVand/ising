import PinDistance
import MassMix

noncomputable section
namespace HardPin
open Finset IsingCover IsingCover.Periodic
variable {V D : Type*} [Fintype D]

def degree (r : D → V) (s : Spin V) : ℕ :=
  ∑ d, if s (r d) then 0 else 1

theorem degree_le (r : D → V) (s : Spin V) : degree r s ≤ Fintype.card D := by
  have h : ∑ _ : D, (1:ℕ) = Fintype.card D := by simp
  exact (sum_le_sum (fun d _ => show (if s (r d) then 0 else 1) ≤ 1 by
    split <;> norm_num)).trans_eq h

theorem spin_degree (r : D → V) (s : Spin V) :
    ∑ d, spin (s (r d)) = (Fintype.card D:ℝ) - 2 * degree r s := by
  rw [show (Fintype.card D:ℝ) = ∑ _ : D, (1:ℝ) by simp]
  unfold degree
  rw [Nat.cast_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  cases h : s (r d) <;> norm_num [spin]

theorem degree_diff (r : D → V) (a b : Spin V) :
    (degree r a : ℝ) - degree r b ≤ ∑ d, gap (r d) (a,b) := by
  unfold degree
  rw [Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro d _
  cases ha : a (r d) <;> cases hb : b (r d) <;> norm_num [gap,ha,hb]

def heat (u z : ℝ) (n : ℕ) := z*(1+u)^n/(1+z*(1+u)^n)
theorem degree_cap {p u z : ℝ} (hr : Spin.Regime p u z)
    (hd : Fintype.card D ≤ 6) (r : D → V) (t : Pair V) :
    |heat u z (degree r t.1) - heat u z (degree r t.2)| ≤
      (1/20:ℝ) * ∑ d, gap (r d) t := by
  have one (a b : Spin V) : heat u z (degree r a) - heat u z (degree r b) ≤
      (1/20:ℝ) * ∑ d, gap (r d) (a,b) := by
    rcases le_total (degree r b) (degree r a) with h|h
    · unfold heat
      linarith [Spin.heat_growth hr h ((degree_le _ _).trans hd),degree_diff r a b]
    have hz := hr.occupied
    have hu := hr.interaction
    have hle : z*(1+u)^degree r a ≤ z*(1+u)^degree r b :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ 1+u) h) hz.le
    apply le_trans _ (show (0:ℝ) ≤ (1/20:ℝ) * ∑ d, gap (r d) (a,b) from
      mul_nonneg (by norm_num) (sum_nonneg fun i _ => by unfold gap; split <;> norm_num))
    rw [sub_nonpos]
    unfold heat
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h := one t.2 t.1
  have eq (d) : gap (r d) (t.2,t.1) = gap (r d) t := by simp [gap,eq_comm]
  simp only [eq] at h
  exact abs_le.mpr ⟨by linarith,one _ _⟩

variable [AddCommGroup V] [Fintype V] [DecidableEq V]
def adj (r : D → V) (i : V) : D ⊕ D → V :=
  Sum.elim (fun d => i + r d) (fun d => i - r d)

theorem interaction_diff (i w : V) (hw : w ≠ 0) (k : ℝ) (s : Spin V) :
    (∑ v, k * spin (Function.update s i false v) *
      spin (Function.update s i false (v+w))) -
    (∑ v, k * spin (Function.update s i true v) *
      spin (Function.update s i true (v+w))) =
    -2*k * (spin (s (i+w)) + spin (s (i-w))) := by
  let f (v : V) := k * spin (Function.update s i false v) *
      spin (Function.update s i false (v+w)) -
    k * spin (Function.update s i true v) * spin (Function.update s i true (v+w))
  rw [← sum_sub_distrib]
  change ∑ v, f v = _
  have hit (v : V) : f v = (if v=i then -2*k*spin (s (i+w)) else 0) +
      (if v=i-w then -2*k*spin (s (i-w)) else 0) := by
    have ha : i+w ≠ i := by simpa
    have hb : i-w ≠ i := by simpa
    by_cases h : v=i
    · subst v; simp [f,ha,hb.symm,spin]; split_ifs <;> ring
    by_cases h' : v=i-w
    · subst v; simp [f,h,spin]; split_ifs <;> ring
    have hg : v+w ≠ i := fun e => h' (eq_sub_iff_add_eq.mpr e)
    simp [f,h,h',hg]
  simp_rw [hit,sum_add_distrib]
  simp
  ring

end HardPin
#print axioms HardPin.degree_cap
#print axioms HardPin.interaction_diff
