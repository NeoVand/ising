import LocalVisibility
noncomputable section
namespace FieldParity.Local
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open WindingBand SpinOverlap
open scoped Classical
open IsingBand SpinSynthesis

theorem cost_rate {h : ℝ} (n : ℕ) :
    cost h n ≤ 4 * rate (2*speed h) n := by
  have he := cosh_pos (2*h)
  have hq : 2*speed h = log (cosh (2*h)) := by unfold speed; ring
  rw [rate,hq,neg_mul,exp_neg,mul_comm (log _),exp_nat_mul,exp_log he,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) (pow_pos he _) ((pow_le_pow_right₀
    (one_le_cosh _) n.le_succ).trans (le_add_of_nonneg_left zero_le_one))

theorem error_rate {h : ℝ} (hh : 0 < h) :
    ∀ᶠ n in atTop, err h n ≤ (major h + 1) * rate (speed h) n := by
  have hs := speed_pos hh
  filter_upwards [IsingTower.absorb (a:=speed h) (b:=2*speed h) (C:=10800)
    (by linarith) 4,eventually_ge_atTop (1:ℕ)] with n hn h1
  rw [err,add_mul,one_mul]
  apply add_le_add le_rfl
  apply le_trans _ hn
  have hs' : ((sides (2*n)).card:ℝ) ≤ (2*(2*(n:ℝ))+1)^2 * 6 := by
    exact_mod_cast sides_card (2*n)
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast h1
  rw [square_card]
  push_cast
  calc
    _ ≤ (3*(n:ℝ))^2 * (2 * ((5*(n:ℝ))^2 * 6 * (4 * rate (2*speed h) n))) := by
      have ht := rate_pos (2 * speed h) n
      have hc := cost_pos h n
      gcongr
      · linarith
      · apply hs'.trans
        gcongr
        linarith
      · exact cost_rate n
    _ = _ := by unfold IsingTower.scale rate; ring

variable {X : Type} {R : ℝ}

def FiniteMatch (κ h c L : ℝ) (D : ∀ n, Dispersion n) (Y : ∀ n, Mom n → X)
    (σ : Patch R → X) : Prop :=
  ∀ᶠ n in atTop, ∀ [NeZero n] {lam : ℝ} {S : Spectrum n}
    (Z : Frame κ h lam S) q y, Here D Y σ n q y →
    ∀ t, 8*t ≤ n → |finiteF κ h n t y.val - Z.covariance q t| ≤ L * rate c n

theorem comparison {κ h c L : ℝ} (hk : 0 ≤ κ) (hh : 0 < h)
    {D : ∀ n, Dispersion n} {Y : ∀ n, Mom n → X} {σ : Patch R → X}
    (hc : c ≤ speed h) (H : FiniteMatch κ h c L D Y σ) :
    Comparison κ h c (major h + 1 + L) D Y σ (corr κ h) := by
  filter_upwards [H,error_rate hh] with n hn he
  intro _ lam S Z q y hy t ht
  have hp : 0 ≤ major h := tsum_nonneg (fun _ => by unfold Bulk.envelope; positivity)
  apply (abs_sub_le _ (finiteF κ h n t y.val) _).trans
  rw [add_mul]
  refine add_le_add ?_ (hn Z q y hy t ht)
  exact ((fourier_error hk hh y.val (show t ≤ n by omega)).trans he).trans
    (mul_le_mul_of_nonneg_left (rate_anti hc n) (by positivity))

end FieldParity.Local
#print axioms FieldParity.Local.cost_rate
#print axioms FieldParity.Local.error_rate
#print axioms FieldParity.Local.comparison
