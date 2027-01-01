import OverlapDisk
import OverlapNormal

/-! Every point of a smaller complex two-dimensional ball is reached
on a real-directed disk. The radius loss is uniform in the direction. -/
noncomputable section
open Set Metric Real
namespace SpinOverlap
abbrev Plane := ℂ × ℂ
def Flat (z : Plane) := z.1.im = 0 ∧ z.2.im = 0
def cr (z : Plane) : Plane := (z.1.re,z.2.re)
def ci (z : Plane) : Plane := (z.1.im,z.2.im)

theorem decomposition (z : Plane) : cr z + Complex.I • ci z = z := by
  ext <;> simp [cr,ci,mul_comm Complex.I,Complex.re_add_im]

theorem cr_le (z : Plane) : ‖cr z‖ ≤ ‖z‖ := by
  simp only [cr,Prod.norm_def,Complex.norm_real,Real.norm_eq_abs]
  exact max_le_max (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)

theorem ci_le (z : Plane) : ‖ci z‖ ≤ ‖z‖ := by
  simp only [ci,Prod.norm_def,Complex.norm_real,Real.norm_eq_abs]
  exact max_le_max (Complex.abs_im_le_norm _) (Complex.abs_im_le_norm _)

theorem slice {z w : Plane} {R y : ℝ}
    (hz : Flat z) (hR : 0 < R) (hy : 0 < y) (hy₁ : y ≤ 1)
    (hw : w ∈ ball z (y*(R/2))) :
    ∃ L : ℂ → Plane, Differentiable ℂ L ∧ MapsTo L cap (ball z R) ∧
      (∀ ζ : ℂ, ζ.im = 0 → Flat (L ζ)) ∧ L (y*Complex.I) = w := by
  let v := (y:ℂ)⁻¹ • ci (w-z)
  rw [mem_ball,dist_eq_norm_sub] at hw
  have hv : ‖v‖ < R/2 := by
    rw [show v = _ from rfl,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hy,inv_mul_lt_iff₀ hy]
    exact (ci_le _).trans_lt hw
  have hx : ‖cr (w-z)‖ < R/2 :=
    (cr_le _).trans_lt (hw.trans_le (mul_le_of_le_one_left (by positivity) hy₁))
  refine ⟨fun ζ => z + (cr (w-z) + ζ • v),by fun_prop,?_,?_,?_⟩
  · intro ζ hζ
    have hζ' : ‖ζ‖ ≤ 1 := by simpa using hζ.1
    rw [mem_ball,dist_eq_norm_sub,add_sub_cancel_left]
    have hs : ‖ζ • v‖ < R/2 := by
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hζ').trans_lt hv
    exact (norm_add_le _ _).trans_lt (by linarith)
  · intro ζ hζ
    simp [Flat,hz.1,hz.2,cr,v,ci,hζ,←Complex.ofReal_inv]
  · have h : (y:ℂ)*Complex.I*(y:ℂ)⁻¹ = Complex.I := by
      rw [mul_comm (y:ℂ),mul_assoc,mul_inv_cancel₀ (by exact_mod_cast hy.ne'),mul_one]
    dsimp only [v]
    rw [smul_smul,h,decomposition,add_sub_cancel]

theorem holomorphic_extension {z : Plane} {R M C δ : ℝ} {B : ℕ → Plane → ℂ}
    (hz : Flat z) (hR : 0 < R) (hC : 0 ≤ C) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hd : ∀ t, DifferentiableOn ℂ (B t) (ball z R))
    (hg : ∀ t w, w ∈ ball z R → ‖B (t+1) w - B t w‖ ≤ C*exp (M*t))
    (hr : ∀ t w, w ∈ ball z R → Flat w → ‖B (t+1) w - B t w‖ ≤ C*exp (-δ*t)) :
    ∃ r ∈ Set.Ioc 0 R, ∃ A : Plane → ℂ, DifferentiableOn ℂ A (ball z r) ∧
      ∀ w ∈ ball z r, Filter.Tendsto (fun t => B t w) Filter.atTop (nhds (A w)) := by
  let y := δ/(4*(M+δ))
  have hy : 0 < y := by unfold y; positivity
  have hy₁ : y ≤ 1 := by
    exact (div_le_iff₀ (by positivity : 0 < 4*(M+δ))).mpr (by linarith)
  have hye : 4*(M+δ)*y ≤ δ := by
    rw [show y = δ/(4*(M+δ)) from rfl,mul_div_cancel₀ _ (by positivity)]
  have hr' : y*(R/2) ≤ R :=
    (mul_le_of_le_one_left (by positivity) hy₁).trans (half_le_self hR.le)
  have hs : Summable (fun t : ℕ => C*exp (-(δ/2)*t)) := by
    simpa only [mul_comm _ (-(δ/2))] using
      (summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr (half_pos hδ))).mul_left C
  refine ⟨y*(R/2),⟨by positivity,hr'⟩,normal_limit isOpen_ball hs
    (fun t => (hd t).mono (ball_subset_ball hr')) ?_⟩
  intro t w hw
  obtain ⟨L,hL,hm,hf,he⟩ := slice hz hR hy hy₁ hw
  rw [←he]
  exact disk_bound (f:=fun ζ => B (t+1) (L ζ) - B t (L ζ)) t hC hM hδ hy.le hy₁ hye
    (((hd (t+1)).sub (hd t)).comp hL.differentiableOn hm)
    (fun _ h => hg t _ (hm h)) (fun _ h h' => hr t _ (hm h) (hf _ h'))

end SpinOverlap
#print axioms SpinOverlap.slice
#print axioms SpinOverlap.holomorphic_extension
