import PoleShift

/-! Separated inputs. Cuts is a finite-volume probabilistic comparison,
not a Fourier assumption. The coefficient estimates and spectral
consequences follow from single-block analytic data and these cuts. -/
noncomputable section
open Filter IsingBand WindingBand
namespace Pole

def error (m δ C : ℝ) (k n t : ℕ) := C*(n:ℝ)^k*rate (m+δ) t

def Cut (κ h m δ C : ℝ) (k : ℕ) (p : Law) (n t : ℕ) [NeZero n] : Prop :=
  ∀ w, |deficit κ h t w - 2*prediction n (amplitude p m t) w| ≤ error m δ C k n t

structure Cuts (κ h m δ C : ℝ) (k : ℕ) (p : Law) (n : ℕ) [NeZero n] : Prop where
  single : Cut κ h m δ C k p n n
  double : Cut κ h m δ C k p n (2*n)
  first : |FieldTower.flux (2*(n:ℝ)^3) (FieldTower.first κ h n) (FieldTower.second κ h n)
      - 4*prediction n (amplitude p m n) 0| ≤ error m δ C k n n
  second : |FieldTower.flux (4*(n:ℝ)^3) (FieldTower.second κ h n) (FieldTower.base κ h (2*n))
      - 8*prediction n (amplitude p m n) 0| ≤ error m δ C k n n

structure GridData (m δ C : ℝ) (p : Law) {n : ℕ} [NeZero n] (D : Dispersion n) : Prop where
  axis : (0:Mom n) ∈ D.Q
  mass : D.ω 0 = m
  minimum : ∀ q ∈ D.Q, m ≤ D.ω q
  branch : ∀ q, Branch p D q m δ C

structure Renewal (m δ C θ : ℝ) (k B : ℕ) (p : Law) : Prop where
  law : Positive p
  cone : Cone p B
  tilted : Tilt p θ
  angle : 0 ≤ θ
  gap : δ ≤ θ/8
  constant : 2 ≤ C
  power : 1 ≤ k

variable {κ h m δ C θ d g b : ℝ} {k B : ℕ} {p : Law} {F : ∀ n, Dispersion n}

theorem Renewal.coefficient (H : Renewal m δ C θ k B p) {n t : ℕ} [NeZero n]
    {D : Dispersion n} (hD : GridData m δ C p D) (ht : 0 < t) (ht' : t ≤ 2*n)
    (hcut : Cut κ h m δ C k p n t) :
    Coefficient κ h (2*B) D t (amplitude p m t) (error m δ C k n t) := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hC : 0 ≤ C := by linarith [H.constant]
  refine ⟨fun x hx => by simp [amplitude,H.cone.supported ht' x hx],?_,?_,hcut⟩
  · intro x _ hf
    apply (H.tilted.angular H.law H.angle H.gap m ht' hf).trans
    apply mul_le_mul_of_nonneg_right _ (rate_pos _ _).le
    have hl : (t:ℝ) ≤ 2*n := by exact_mod_cast ht'
    apply hl.trans
    apply mul_le_mul H.constant _ (by positivity) hC
    simpa using (pow_le_pow_right₀ hn H.power)
  · intro q
    apply ((hD.branch q).bound H.cone hC ht ht').trans
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC (one_le_pow₀ hn))
      (rate_pos _ _).le

theorem Renewal.coefficients (H : Renewal m δ C θ k B p)
    (hD : ∀ᶠ n in atTop, ∀ [NeZero n], GridData m δ C p (F n))
    (hcut : ∀ᶠ n in atTop, ∀ [NeZero n], Cuts κ h m δ C k p n) :
    Coefficients κ h m (m+δ) C k (2*B) F := by
  filter_upwards [hD,hcut] with n D cut
  intro _
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  exact ⟨_,_,D.axis,D.mass,D.minimum,H.coefficient D hn (by omega) cut.single,
    H.coefficient D (by omega) le_rfl cut.double, cut.first,cut.second⟩

theorem spectrum_of_renewal (hκ : 0 < κ) (hmd : m ≤ d) (hdg : d < g) (hgb : g < b)
    (hb : b < 2*m) (hβ : b < m+δ) (H : Renewal m δ C θ k B p)
    (hD : ∀ᶠ n in atTop, ∀ [NeZero n], GridData m δ C p (F n))
    (hcut : ∀ᶠ n in atTop, ∀ [NeZero n], Cuts κ h m δ C k p n) :
    ∃ (s : ∀ n, Spectrum n) (l : ℕ → ℝ), ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      Result κ h m b d g (F n) (l n) (s n) :=
  spectrum_of_coefficients hκ hmd hdg hgb hb hβ (by linarith [H.constant])
    (H.coefficients hD hcut)

end Pole
#print axioms Pole.Renewal.coefficient
#print axioms Pole.Renewal.coefficients
#print axioms Pole.spectrum_of_renewal
