import OverlapFrame

/-! Centered single-spin variables and time-separated expectations under
the exact stochastic transition of the finite Ising transfer matrix. -/
noncomputable section
open Finset Spin IsingBand FieldBand WindingBand Real
open scoped ComplexConjugate
namespace SpinOverlap

variable {T : Type} [Fintype T] [DecidableEq T] {W : Finset T → Finset T → ℝ}
    {v μ : Fn T}

def site (i : T) : Fn T := fun x => spin x i

omit [Fintype T] in
theorem pack_site (i : T) : pack (site i) = ((-2:ℝ):ℂ) • pack (single i) := by
  have h : site i = K 1 + (-2:ℝ) • single i := by
    funext x
    simp [site,spin,down,K,single,hit,sub_eq_add_neg]
  rw [h,map_add,map_smul,pack_K,zero_add,Complex.coe_smul]

def centered (μ f : Fn T) := f - K ((∑ x, μ x * f x) / ∑ x, μ x)

omit [DecidableEq T] in
theorem mean_zero (H : StationaryForm W v μ) (f : Fn T) :
    zeroMean μ (centered μ f) := by
  have hu : 0 < ∑ x, μ x := sum_pos (fun x _ => H.pos x) univ_nonempty
  simp only [zeroMean,centered,Pi.sub_apply,K,mul_sub,sum_sub_distrib,← sum_mul]
  rw [mul_comm (∑ x, μ x),div_mul_cancel₀ _ hu.ne',sub_self]

theorem center_eq (μ f : Fn T) : pack (centered μ f) = pack f := by
  rw [centered,map_sub,pack_K,sub_zero]

theorem image_centered (H : StationaryForm W v μ) {f : Fn T} (hf : zeroMean μ f) :
    toHilbert H (pack f) = weigh μ f := by
  have hz : zeroMean μ 0 := by simp [zeroMean]
  simpa [pairC,imageC,joinC] using hilbert_pair H hf hz

theorem power (H : StationaryForm W v μ) {f : Fn T} (hf : zeroMean μ f) (t : ℕ) :
    (hilbertOp H ^ t) (liftedEq H (pack f)) = liftedEq H (pack ((expect W v ^ t) f)) ∧
    zeroMean μ ((expect W v ^ t) f) := by
  induction t with
  | zero => simpa using hf
  | succ t ih =>
    obtain ⟨he,hm⟩ := packed_invariant H ih.2
    simp only [pow_succ',Module.End.mul_apply,ih.1,he,intertwines]
    exact ⟨trivial,hm⟩

theorem pair (H : StationaryForm W v μ) (f g : Fn T) (t : ℕ) :
    inner ℂ (liftedEq H (pack f)) ((hilbertOp H ^ t) (liftedEq H (pack g))) =
      ((∑ x, μ x * centered μ f x * (expect W v ^ t) (centered μ g) x : ℝ) : ℂ) := by
  rw [← center_eq μ f,← center_eq μ g,(power H (mean_zero H g) t).1]
  change inner ℂ (toHilbert H _) (toHilbert H _) = _
  rw [image_centered H (mean_zero H _),image_centered H (power H (mean_zero H g) t).2]
  exact weigh_inner H _ _

namespace Frame
variable {n : ℕ} [NeZero n] {κ h lam : ℝ} {S : Spectrum n}
variable (Z : Frame κ h lam S)

def factor : ℝ := 1 / ((n:ℝ)*√(∑ x, Z.μ x))

theorem expansion (q : Mom n) :
    Z.signal q = ∑ i, ((Z.factor:ℂ)*physicalGrid n q i) • liftedEq Z.H (pack (site i)) := by
  rw [signal,wave,Z.character,map_sum,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [pack_site,map_smul,map_smul,smul_smul,smul_smul]
  congr 1
  unfold normalization factor
  push_cast
  ring

def corr (i j : Mom n) (t : ℕ) : ℝ :=
  (∑ x, Z.μ x * centered Z.μ (site i) x *
    (expect (Mat n κ h) Z.v ^ t) (centered Z.μ (site j)) x) / ∑ x, Z.μ x

theorem scale (a : ℝ) (u v : ℂ) :
    conj ((Z.factor:ℂ)*u) * (((Z.factor:ℂ)*v) * (a:ℂ)) =
    (conj u * v) * (((a / ∑ x, Z.μ x) / (n:ℝ)^2 : ℝ) : ℂ) := by
  have hμ : 0 < ∑ x, Z.μ x := sum_pos (fun x _ => Z.H.pos x) univ_nonempty
  have he : Z.factor * Z.factor * a = a / (∑ x, Z.μ x) / (n:ℝ)^2 := by
    unfold factor
    rw [←sq,div_pow,mul_pow,sq_sqrt hμ.le]
    ring
  rw [←he,map_mul,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_mul]
  ring

private theorem scalar_pair (u v : ℂ) (x y : Z.U) :
    inner ℂ (u • x) (v • y) = conj u * (v * inner ℂ x y) := by
  exact (inner_smul_left x (v • y) u).trans (congrArg (conj u * ·) (inner_smul_right x y v))

theorem fourier (q : Mom n) (t : ℕ) :
    Z.covariance q t =
      ∑ i, ∑ j, (conj (physicalGrid n q i) * physicalGrid n q j).re *
        (Z.corr i j t / (n:ℝ)^2) := by
  rw [covariance,Z.expansion,map_sum,sum_inner,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul,Z.scalar_pair,pair,Z.scale]
  simp only [corr,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

end Frame
end SpinOverlap
#print axioms SpinOverlap.pair
#print axioms SpinOverlap.Frame.expansion
#print axioms SpinOverlap.Frame.fourier
