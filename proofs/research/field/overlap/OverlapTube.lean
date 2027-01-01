import OverlapSlice
import OverlapRate

/-! The input functions are bulk finite-time Fourier transforms and
the dispersion. No analytic extension of the residue is assumed. -/
noncomputable section
open Set Filter Topology Metric Real IsingBand
namespace SpinOverlap
variable {X : Type} [TopologicalSpace X] {ω A : X → ℝ} {F : X → ℕ → ℝ}
  {C d g : ℝ} {p : X → Plane} {z : Plane}

def Tube (p : X → Plane) (ω : X → ℝ) (F : X → ℕ → ℝ) (z : Plane) : Prop :=
  Flat z ∧ ∃ R > 0, ∃ M ≥ 0, ∃ K ≥ 0,
    ∃ (W : Plane → ℂ) (G : ℕ → Plane → ℂ),
    (∀ w ∈ ball z R, Flat w → ∃ x, p x = w) ∧
    DifferentiableOn ℂ W (ball z R) ∧
    (∀ t, DifferentiableOn ℂ (G t) (ball z R)) ∧
    (∀ w ∈ ball z R, (W w).re ≤ M ∧ ∀ t, ‖G t w‖ ≤ K) ∧
    ∀ x, p x ∈ ball z R → W (p x) = ω x ∧ ∀ t, G t (p x) = F x t

def Holomorphic (p : X → Plane) (A : X → ℝ) (z : Plane) : Prop :=
  ∃ r > 0, ∃ a : Plane → ℂ, DifferentiableOn ℂ a (ball z r) ∧
    ∀ x, p x ∈ ball z r → a (p x) = A x

theorem Amplitude.increment (H : Amplitude C d g ω F A) (hg : d < g) (x : X) (t : ℕ) :
    |tilt (ω x) (F x) (t+1) - tilt (ω x) (F x) t| ≤ (2*C)*rate (g-d) t := by
  have hC : 0 ≤ C := (H.bounds x).1.trans (H.bounds x).2.1
  have hle : rate (g-d) (t+1) ≤ rate (g-d) t := by
    apply exp_le_exp.mpr
    push_cast
    linarith
  exact (abs_sub_le _ (A x) _).trans (by
    rw [abs_sub_comm (A x)]
    linarith only [H.error x t,H.error x (t+1),mul_le_mul_of_nonneg_left hle hC])

theorem Amplitude.holomorphic (H : Amplitude C d g ω F A) (hg : d < g)
    (ht : Tube p ω F z) : Holomorphic p A z := by
  obtain ⟨hz,R,hR,M,hM,K,hK,W,G,hcover,hw,hG,hb,hcomp⟩ := ht
  let B : ℕ → Plane → ℂ := fun t w => Complex.exp (W w * t) * G t w
  have hd : ∀ t, DifferentiableOn ℂ (B t) (ball z R) := by
    intro t
    exact (hw.mul_const _).cexp.mul (hG t)
  have hreal (t : ℕ) (x : X) (hx : p x ∈ ball z R) :
      B t (p x) = tilt (ω x) (F x) t := by
    dsimp only [B]
    rw [(hcomp x hx).1,(hcomp x hx).2 t,tilt,rate,
      neg_mul,exp_neg,div_inv_eq_mul,mul_comm,Complex.ofReal_mul,Complex.ofReal_exp,
      Complex.ofReal_mul,Complex.ofReal_natCast]
  let T := max (K*(exp M + 1)) (2*C)
  have hT : 0 ≤ T := le_trans (by positivity) (le_max_left _ _)
  have hmax (t : ℕ) (w : Plane) (h : w ∈ ball z R) : ‖B t w‖ ≤ K*exp (M*t) := by
    simp only [B,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.natCast_re,
      Complex.natCast_im,mul_zero,sub_zero]
    rw [mul_comm]
    exact mul_le_mul ((hb w h).2 t) (exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (hb w h).1 (Nat.cast_nonneg _))) (exp_pos _).le hK
  have h1 (t : ℕ) (w : Plane) (h : w ∈ ball z R) :
      ‖B (t+1) w - B t w‖ ≤ T * exp (M*t) := by
    refine (norm_sub_le _ _).trans ((add_le_add (hmax _ _ h) (hmax _ _ h)).trans ?_)
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
    push_cast
    rw [mul_add,mul_one,exp_add]
    exact le_of_eq (by ring)
  have h2 (t : ℕ) (w : Plane) (h : w ∈ ball z R) (hf : Flat w) :
      ‖B (t+1) w - B t w‖ ≤ T * exp (-(g-d)*t) := by
    obtain ⟨x,rfl⟩ := hcover w h hf
    rw [hreal _ _ h,hreal _ _ h,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (H.increment hg x t).trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (exp_pos _).le)
  obtain ⟨r,⟨hr,hr'⟩,a,ha,hl⟩ := holomorphic_extension hz hR hT hM (sub_pos.mpr hg) hd h1 h2
  refine ⟨r,hr,a,ha,?_⟩
  intro x hx
  apply tendsto_nhds_unique (hl (p x) hx)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (decay (sub_pos.mpr hg) C)
  intro t
  rw [hreal _ _ (ball_subset_ball hr' hx),←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
  exact H.error x t

end SpinOverlap
#print axioms SpinOverlap.Amplitude.increment
#print axioms SpinOverlap.Amplitude.holomorphic
