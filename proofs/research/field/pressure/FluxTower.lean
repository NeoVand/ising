import Tower
import Diagonal

/-!
From three finite doubling ratios to the normalized pressure amplitude.
There is no asymptotic assumption on the difference from the bulk in
the finite-size inputs. The limiting pressure is assumed to exist.
-/
noncomputable section
open Filter Topology Real IsingTower
namespace FieldTower

/-- One minus the ratio of the doubled partition sum to the squared
base partition sum. v is the volume of the smaller box. -/
def flux (v p q : ℝ) := 1 - exp (-(2*v*(p-q)))

theorem invert (v p q : ℝ) : loss (flux v p q) = 2*v*(p-q) := by
  unfold flux loss
  rw [sub_sub_cancel, log_exp, neg_neg]

/-- Purely finite inputs. f is a proposed common one-direction contribution.
p, r, s are the pressures on (n,n,n), (n,n,2n), (n,2n,2n). -/
structure Fit (v p r s t f u e : ℝ) : Prop where
  q₀ : 0 ≤ flux v p r ∧ flux v p r ≤ u
  q₁ : 0 ≤ flux (2*v) r s ∧ flux (2*v) r s ≤ u
  q₂ : 0 ≤ flux (4*v) s t ∧ flux (4*v) s t ≤ u
  approx₀ : |flux v p r - 2*f| ≤ e
  approx₁ : |flux (2*v) r s - 4*f| ≤ e
  approx₂ : |flux (4*v) s t - 8*f| ≤ e

variable {v p r s t f u e : ℝ}

theorem single_fit (hu : u ≤ 1/2) (he : u^2 ≤ e)
    (hq : 0 ≤ flux v p r ∧ flux v p r ≤ u)
    {b : ℝ} (ha : |flux v p r - b| ≤ e) : |2*v*(p-r)-b| ≤ 3*e := by
  have h := IsingDiagonal.log_error hq.1 (hq.2.trans hu)
  change |loss (flux v p r) - _| ≤ _ at h
  rw [invert] at h
  have hsq := pow_le_pow_left₀ hq.1 hq.2 2
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h,hsq,he,abs_le.mp ha]

theorem fit_error (h : Fit v p r s t f u e) (hu : u ≤ 1/2) (he : u^2 ≤ e) :
    |v*(p-t)-3*f| ≤ 3*e ∧ |v*(p-t)-3*(v*(p-r))| ≤ 8*e := by
  have h₀ := single_fit hu he h.q₀ h.approx₀
  have h₁ := single_fit hu he h.q₁ h.approx₁
  have h₂ := single_fit hu he h.q₂ h.approx₂
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [abs_le.mp h₀,abs_le.mp h₁,abs_le.mp h₂,sq_nonneg u,he]

theorem drop_bounds (h : Fit v p r s t f u e) (hu : u ≤ 1/2) (hv : 1 ≤ v) :
    0 ≤ p-t ∧ p-t ≤ 2*u := by
  have h₀ := loss_bounds h.q₀.1 (h.q₀.2.trans hu)
  have h₁ := loss_bounds h.q₁.1 (h.q₁.2.trans hu)
  have h₂ := loss_bounds h.q₂.1 (h.q₂.2.trans hu)
  rw [invert] at h₀ h₁ h₂
  have hn : 0 ≤ u := h.q₀.1.trans h.q₀.2
  have hbase : 0 ≤ v*(p-t) := by
    linarith only [h₀.1,h₁.1,h₂.1,h.q₀.1,h.q₁.1,h.q₂.1]
  have hlo : 0 ≤ p-t := nonneg_of_mul_nonneg_right hbase (by linarith : 0 < v)
  have hmul := mul_nonneg (sub_nonneg.mpr hv) hlo
  exact ⟨hlo,by linarith only [h₀.2,h₁.2,h₂.2,h.q₀.2,h.q₁.2,h.q₂.2,hn,hmul]⟩

theorem square (a : ℝ) (n : ℕ) :
    scale a (2*n) = scale (2*a) n ∧ scale (2*a) n = (scale a n)^2 := by
  unfold scale
  rw [sq,← exp_add]
  push_cast
  constructor <;> congr 1 <;> ring

theorem tail {P a : ℝ} {y : ℕ → ℝ} (ha : 0 < a)
    (hl : Tendsto y atTop (𝓝 P))
    (hd : ∀ᶠ n : ℕ in atTop, 0 ≤ y n-y (2*n) ∧ y n-y (2*n) ≤ 2*scale a n) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ y n-P ∧ y n-P ≤ 4*scale a n := by
  have ht : Tendsto (fun n => y n-4*scale a n) atTop (𝓝 P) := by
    simpa using hl.sub ((vanishes ha).const_mul 4)
  have inc : ∀ᶠ n in atTop, y n-4*scale a n ≤ y (2*n)-4*scale a (2*n) := by
    filter_upwards [hd, (vanishes ha).eventually
      (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n h hs
    rw [(square a n).1,(square a n).2]
    nlinarith [scale_pos a n]
  have dec : ∀ᶠ n in atTop, -y n ≤ -y (2*n) := by
    filter_upwards [hd] with n h
    linarith [h.1]
  filter_upwards [dyadic hl.neg dec,dyadic ht inc] with n h g
  change -y n ≤ -P at h
  constructor <;> linarith

theorem normalized {P a b : ℝ} {y r₁ r₂ F : ℕ → ℝ}
    (ha : 0 < a) (hb : b < 2*a) (hl : Tendsto y atTop (𝓝 P))
    (hfit : ∀ᶠ n : ℕ in atTop, Fit ((n:ℝ)^3) (y n) (r₁ n) (r₂ n) (y (2*n))
      (F n) (scale a n) (scale b n)) :
    ∀ᶠ n : ℕ in atTop, |(n:ℝ)^3*(y n-P)-3*F n| ≤ 4*scale b n ∧
      |(n:ℝ)^3*(y n-P)-3*((n:ℝ)^3*(y n-r₁ n))| ≤ 9*scale b n := by
  have hs := (vanishes ha).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  have hd : ∀ᶠ n : ℕ in atTop, 0 ≤ y n-y (2*n) ∧ y n-y (2*n) ≤ 2*scale a n := by
    filter_upwards [hfit, hs, eventually_ge_atTop 1] with n h h' hn
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact drop_bounds h h'.le (one_le_pow₀ h1)
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by decide : 0 < 2)) tendsto_id
  filter_upwards [hfit,hs,ht.eventually (tail ha hl hd),absorb (C:=4) hb 3]
    with n h h' hp he
  change 0 ≤ y (2*n)-P ∧ y (2*n)-P ≤ 4*scale a (2*n) at hp
  have hsq : (scale a n)^2 ≤ scale b n := (square a n).2.symm.trans_le (scale_anti hb.le n)
  obtain ⟨h₁,h₂⟩ := fit_error h h'.le hsq
  rw [(square a n).1] at hp
  have hp' := mul_le_mul_of_nonneg_left hp.2 (show (0:ℝ) ≤ (n:ℝ)^3 by positivity)
  have hnn := mul_nonneg (show (0:ℝ) ≤ (n:ℝ)^3 by positivity) hp.1
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [abs_le.mp h₁,abs_le.mp h₂,hp',he,hnn,scale_pos b n]
end FieldTower
#print axioms FieldTower.invert
#print axioms FieldTower.single_fit
#print axioms FieldTower.fit_error
#print axioms FieldTower.drop_bounds
#print axioms FieldTower.square
#print axioms FieldTower.tail
#print axioms FieldTower.normalized
