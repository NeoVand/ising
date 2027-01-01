import ShiftMass

/-! The three errors at intermediate layer separation. The two energies
in the bounds are the true transfer gap and the limiting dispersion.
The scale N makes the loss in tilting the locality error explicit. -/
noncomputable section
open Real IsingBand Filter Topology
namespace SpinOverlap

def tilt (ω : ℝ) (f : ℕ → ℝ) (t : ℕ) := f t / rate ω t

theorem divide (a b : ℝ) (t : ℕ) :
    rate a t / rate b t = rate (a-b) t := by
  unfold rate
  rw [←exp_sub]
  congr 1
  ring

theorem rate_le {a : ℝ} (ha : 0 ≤ a) (t : ℕ) : rate a t ≤ 1 :=
  exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (by positivity))

theorem vanish {a : ℝ} (ha : 0 < a) : Tendsto (rate a) atTop (𝓝 0) :=
  IsingTower.vanishes ha

structure Window (C c b d g ω A : ℝ) (n : ℕ) (f : ℕ → ℝ) : Prop where
  lower : 0 ≤ A
  upper : A ≤ C
  bound : ω ≤ d
  errors : ∃ E : ℝ, ∃ v : ℕ → ℝ,
    |-E + ω| ≤ 2 * rate (b-d) n / n ∧
    (∀ t, 8*t ≤ n → |f t-v t| ≤ C * rate c n) ∧
    A ≤ v 0 ∧ |v 0| ≤ C ∧
    (∀ t, |v t-A*rate E t| ≤ C * rate g t)

variable {C c b d g ω A E : ℝ} {N n t : ℕ} {f : ℕ → ℝ}

theorem energy_error (hn : 0 < (n : ℝ))
    (hs : 2 * rate (b-d) n ≤ 1)
    (he : |-E+ω| ≤ 2 * rate (b-d) n / n) (ht : t ≤ n) :
    |rate E t / rate ω t - 1| ≤ 4 * rate (b-d) n := by
  have h₀ := (le_div_iff₀ hn).1 he
  have h₁ : |(-E+ω)*(t:ℝ)| ≤ 2 * rate (b-d) n := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t)]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast ht : (t:ℝ) ≤ n)
      (abs_nonneg _)).trans h₀
  rw [divide,rate,show -(E-ω) = -E+ω by ring]
  exact (abs_exp_sub_one_le (h₁.trans hs)).trans (by linarith)

theorem local_error (hc : 0 < c)
    (hω : ω ≤ d) (hN : 2*d ≤ c*(N:ℝ)) (ht : N*t ≤ n) :
    rate c n / rate ω t ≤ rate (c/2) n := by
  have htn := mul_le_mul_of_nonneg_left (by exact_mod_cast ht : (N:ℝ)*t ≤ n) hc.le
  have hw := mul_le_mul_of_nonneg_right hω (Nat.cast_nonneg t)
  have hw' := mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg t)
  unfold rate
  rw [←exp_sub]
  apply exp_le_exp.mpr
  linarith

theorem Window.approx (w : Window C c b d g ω A n f)
    (hc : 0 < c) (hN : 2*d ≤ c*(N:ℝ)) (h8 : 8 ≤ N)
    (hn : 0 < n) (hs : 2 * rate (b-d) n ≤ 1) (ht : N*t ≤ n) :
    |tilt ω f t - A| ≤ 5*C * rate (min (c/2) (b-d)) n + C*rate (g-d) t := by
  obtain ⟨lo,up,hw,E,v,he,hl,_,_,hg⟩ := w
  have hp := lo.trans up
  have h8t : 8*t ≤ n := (Nat.mul_le_mul_right _ h8).trans ht
  have hω := rate_pos ω t
  have h₁ : |(f t-v t) / rate ω t| ≤ C*rate (min (c/2) (b-d)) n := by
    rw [abs_div,abs_of_pos hω]
    refine (div_le_div_of_nonneg_right (hl _ h8t) hω.le).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((local_error hc hw hN ht).trans
      (rate_anti (min_le_left _ _) _)) hp
  have h₂ : |(v t - A*rate E t) / rate ω t| ≤ C * rate (g-d) t := by
    rw [abs_div, abs_of_pos hω]
    refine (div_le_div_of_nonneg_right (hg t) hω.le).trans ?_
    rw [mul_div_assoc,divide]
    exact mul_le_mul_of_nonneg_left (rate_anti (by linarith) _) hp
  have h₃ : |A * (rate E t/rate ω t - 1)| ≤ C * (4*rate (min (c/2) (b-d)) n) := by
    rw [abs_mul,abs_of_nonneg lo]
    apply mul_le_mul up _ (abs_nonneg _) hp
    apply (energy_error (by exact_mod_cast hn) hs he (by omega : t ≤ n)).trans
    exact mul_le_mul_of_nonneg_left (rate_anti (min_le_right _ _) _) (by norm_num)
  have htot := abs_add_le ((f t - v t) / rate ω t + (v t - A*rate E t) / rate ω t)
    (A * (rate E t/rate ω t - 1))
  rw [show tilt ω f t - A = (f t-v t)/rate ω t + (v t-A*rate E t)/rate ω t +
    A * (rate E t/rate ω t - 1) by unfold tilt; ring]
  exact htot.trans ((add_le_add (abs_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add h₁ h₂) h₃).trans (le_of_eq (by ring))))

end SpinOverlap
#print axioms SpinOverlap.energy_error
#print axioms SpinOverlap.local_error
#print axioms SpinOverlap.Window.approx
