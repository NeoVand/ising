import ShiftCoefficient

/-! A weak quantitative minimum of the dispersion fixes the momentum
of the largest centered transfer eigenvalue, including its simplicity. -/
noncomputable section
open Finset IsingBand Real Filter
namespace WindingBand
variable {κ h m d g b c : ℝ} {n : ℕ} [NeZero n]
  {D : Dispersion n} {lam : ℝ} {S : Spectrum n}

/-- This lower bound is only required at nonzero grid points inside Q.
For positive curvature and an isolated minimum it is the natural n⁻² scale. -/
def MinimumGap (D : Dispersion n) (m c : ℝ) : Prop :=
  ∀ q ∈ D.Q, q ≠ 0 → c ≤ (n:ℝ)^2*(D.ω q - m)

/-- No other centered mode reaches the selected zero-momentum ratio. -/
def SimpleOrigin (S : Spectrum n) : Prop :=
  ∀ i ∈ S.modes, S.rho 0 ≤ S.val i → i = S.pick 0

theorem principal_gap (H : MinimumGap D m c) {q} (hq : q ≠ 0) :
    (n+c)*D.principal n q ≤ n*rate m n := by
  have hn : 0 ≤ (n:ℝ) := by positivity
  unfold Dispersion.principal
  split
  · next hmem =>
    have hi : n+c ≤ (n:ℝ)*exp ((D.ω q-m)*n) := by
      nlinarith only [H q hmem hq,mul_le_mul_of_nonneg_left
        (add_one_le_exp ((D.ω q-m)*n)) hn]
    refine (mul_le_mul_of_nonneg_right hi (rate_pos _ _).le).trans_eq ?_
    rw [mul_assoc,rate,← exp_add,rate]
    congr 2
    ring
  · rw [mul_zero]
    exact mul_nonneg hn (rate_pos _ _).le

theorem Result.simple (H : Result κ h m b d g D lam S)
    (hmd : m ≤ d) (hgap : MinimumGap D m c) (hc : 0 < c)
    (hn : c ≤ n) (hs : (6/c)*(n:ℝ)*rate b n ≤ rate m n) : SimpleOrigin S := by
  have hp := H.pressure_modes
  have hr := rate_pos b n
  have h₀ := hp.leading 0
  simp only [Dispersion.principal,ite_eq_left H.axis.1,H.axis.2] at h₀
  intro i hi hu
  have hq : S.mom i = 0 := by
    by_contra hne
    have hv : S.rho 0 ^ n ≤ S.rho (S.mom i) ^ n :=
      pow_le_pow_left₀ (S.nonneg _ (S.pick_mem 0)) (hu.trans (S.largest i hi)) _
    have ht : rate m n - 2*rate b n ≤ D.principal n (S.mom i) := by
      linarith only [hv,(abs_le.mp h₀).1,(abs_le.mp (hp.leading (S.mom i))).2]
    have hx := (mul_le_mul_of_nonneg_left ht (show 0 ≤ (n:ℝ)+c by positivity)).trans
      (principal_gap hgap hne)
    have hy : 6*(n:ℝ)*rate b n ≤ c*rate m n := by
      have h := mul_le_mul_of_nonneg_left hs hc.le
      rwa [show c*(6/c*(n:ℝ)*rate b n)=6*(n:ℝ)*rate b n by field_simp] at h
    linarith only [hx,hy,mul_le_mul_of_nonneg_right hn hr.le,mul_pos hc hr]
  obtain ⟨j,⟨hj,hj₀,hv⟩,_⟩ := (H.isolated 0 H.axis.1 (by rw [H.axis.2]; exact hmd)).1
  have hx : exp (-g) < S.rho 0 := by
    have hh := S.largest j hj
    rw [hj₀] at hh
    exact ((below_iff (H.strict j hj).1).mp hv).trans_le hh
  exact H.sparse i hi _ (S.pick_mem 0) (hq.trans (S.pick_mom 0).symm) (hx.trans_le hu) hx

theorem simple_origin {β C : ℝ} {k M : ℕ} {F : ∀ n, Dispersion n}
    (hκ : 0 < κ) (hmd : m ≤ d) (hdg : d < g) (hgb : g < b)
    (hb : b < 2*m) (hβ : b < β) (hC : 0 ≤ C) (hc : 0 < c)
    (H : Coefficients κ h m β C k M F)
    (Hgap : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], MinimumGap (F n) m c) :
    ∃ (s : ∀ n, Spectrum n) (l : ℕ → ℝ), ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      Result κ h m b d g (F n) (l n) (s n) ∧ SimpleOrigin (s n) := by
  obtain ⟨s,l,h⟩ := spectrum_of_coefficients hκ hmd hdg hgb hb hβ hC H
  refine ⟨s,l,?_⟩
  have hmb := hmd.trans_lt (hdg.trans hgb)
  filter_upwards [h,Hgap,IsingTower.absorb (C:=6/c) hmb 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop c)]
    with n hn hg hs hc'
  intro _
  rw [pow_one] at hs
  exact ⟨hn,Result.simple hn hmd hg hc hc' hs⟩

end WindingBand
#print axioms WindingBand.principal_gap
#print axioms WindingBand.Result.simple
#print axioms WindingBand.simple_origin
