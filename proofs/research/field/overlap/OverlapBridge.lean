import OverlapFrame
import ShiftCoefficient

/-! From pressure coefficients, grid sampling and unscaled covariance
locality to continuous nonzero spin residue and normalized overlap. -/
noncomputable section
open Filter Topology Real Spin IsingBand FieldBand WindingBand
namespace SpinOverlap

variable {X : Type} [TopologicalSpace X]
  {D : ∀ n, Dispersion n} {ω : X → ℝ} {F : X → ℕ → ℝ}
  {κ h m β K b d g C c : ℝ} {k M : ℕ} {x₀ : X}

structure Mesh (D : ∀ n, Dispersion n) (d : ℝ) (ω : X → ℝ) where
  samples : ∀ n, Mom n → X → Prop
  compatible : ∀ n (q : Mom n) x, samples n q x →
    q ∈ (D n).Q ∧ (D n).ω q ≤ d ∧ (D n).ω q = ω x
  dense : ∀ x, ∃ z : ℕ → X, Tendsto z atTop (𝓝 x) ∧
    ∀ᶠ n in atTop, ∃ q, samples n q (z n)

def Locality (P : Mesh D d ω) (κ h C c : ℝ) (F : X → ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ [NeZero n] {lam : ℝ} {S : Spectrum n}
    (Z : Frame κ h lam S) q x, P.samples n q x →
    (∀ t, 8*t ≤ n → |F x t - Z.covariance q t| ≤ C*rate c n) ∧ Z.covariance q 0 ≤ C

def Observations (P : Mesh D d ω) (κ h C c b g : ℝ) (F : X → ℕ → ℝ)
    (s : ∀ n, Spectrum n) (l : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ [NeZero n], Nonempty (Frame κ h (l n) (s n)) ∧
    ∀ (Z : Frame κ h (l n) (s n)) q x, P.samples n q x →
      Sees C c b d g (ω x) (Z.weight q) (Z.covariance q 0) n (F x)

variable {P : Mesh D d ω} {s : ∀ n, Spectrum n} {l : ℕ → ℝ}

theorem Locality.observations (L : Locality P κ h C c F)
    (H : ∀ᶠ n in atTop, ∀ [NeZero n], Result κ h m b d g (D n) (l n) (s n)) :
    Observations P κ h C c b g F s l := by
  filter_upwards [H,L] with n hn hL
  intro i
  refine ⟨frame hn.pressure_modes.data,?_⟩
  intro Z q x hx
  obtain ⟨hq,hd,hw⟩ := P.compatible n q x hx
  rw [←hw]
  exact Z.observes hn q hq hd (F x) (hL Z q x hx).1 (hL Z q x hx).2

theorem Observations.approximates (H : Observations P κ h C c b g F s l) (x : X) :
    Approximates C c b d g ω F x := by
  obtain ⟨z,hz,h⟩ := P.dense x
  let W := fun n a => Window C c b d g (ω (z n)) a n (F (z n))
  have hW : ∀ᶠ n in atTop, ∃ a, W n a := by
    filter_upwards [H,h,eventually_gt_atTop 0] with n hn hq hpos
    let _ : NeZero n := ⟨hpos.ne'⟩
    obtain ⟨Z⟩ := hn.1
    obtain ⟨q,hq⟩ := hq
    exact ⟨Z.weight q,(hn.2 Z q _ hq).1⟩
  classical
  refine ⟨z,hz,fun n => if he : ∃ a, W n a then he.choose else 0,?_⟩
  filter_upwards [hW] with n he
  rw [dite_eq_left he]
  exact he.choose_spec

def Visible (P : Mesh D d ω) (κ h : ℝ) (F : X → ℕ → ℝ)
    (s : ∀ n, Spectrum n) (l : ℕ → ℝ) (A : X → ℝ) (x₀ : X) : Prop :=
  ∃ a > 0, ∃ η > 0, (∀ᶠ x in 𝓝 x₀, a ≤ A x) ∧
    (∀ x, a ≤ A x → ContinuousAt (fun y => A y / F y 0) x) ∧
    ∀ᶠ n in atTop, ∀ [NeZero n], Nonempty (Frame κ h (l n) (s n)) ∧
      ∀ (Z : Frame κ h (l n) (s n)) q x, P.samples n q x → a ≤ A x →
        a/2 ≤ Z.weight q ∧ Z.weight q ≤ Z.covariance q 0 ∧
        |Z.weight q - A x| ≤ rate η n ∧
        |Z.weight q/Z.covariance q 0 - A x/F x 0| ≤ (4/a)*rate η n

theorem spin_of_coefficients
    (hκ : 0 < κ) (hmd : m ≤ d) (hdg : d < g) (hgb : g < b)
    (hb : b < 2*m) (hβ : b < β) (hK : 0 ≤ K)
    (H : Coefficients κ h m β K k M D)
    (hc : 0 < c) (L : Locality P κ h C c F)
    (hw : Continuous ω) (hf : ∀ t, Continuous (fun x => F x t))
    (hm : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, rate (ω x₀ + ε) t ≤ F x₀ t) :
    ∃ (s : ∀ n, Spectrum n) (l : ℕ → ℝ) (A : X → ℝ),
      (∀ᶠ n in atTop, ∀ [NeZero n], Result κ h m b d g (D n) (l n) (s n)) ∧
      Amplitude C d g ω F A ∧ 0 < A x₀ ∧ Visible P κ h F s l A x₀ := by
  obtain ⟨s,l,hres⟩ := spectrum_of_coefficients hκ hmd hdg hgb hb hβ hK H
  have obs := L.observations hres
  have R : Rates c b d g := ⟨hc,hdg.trans hgb,hdg⟩
  obtain ⟨A,hA⟩ := amplitude_exists R hw hf obs.approximates
  obtain ⟨a,ha,hnear⟩ := hA.lower hdg _ hm
  obtain ⟨η,hη,hrate⟩ := convergence R hA
    ((hA.bounds x₀).1.trans (hA.bounds x₀).2.1) ha
  refine ⟨s,l,A,hres,hA,hA.center hdg _ hm,a,ha,η,hη,hnear,?_,?_⟩
  · intro x hx
    exact hA.continuous.continuousAt.div (hf 0).continuousAt
      (ha.trans_le (hx.trans (hA.bounds x).2.2)).ne'
  filter_upwards [obs,hrate] with n ho hr
  intro i
  exact ⟨ho.1,fun Z q x hq hx => hr x _ _ hx (ho.2 Z q x hq)⟩

end SpinOverlap
#print axioms SpinOverlap.Locality.observations
#print axioms SpinOverlap.Observations.approximates
#print axioms SpinOverlap.spin_of_coefficients
