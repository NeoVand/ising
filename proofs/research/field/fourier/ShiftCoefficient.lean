import ShiftAlias

/-! Reduction to cyclic coefficients, avoiding an integral quadrature
hypothesis. The normalization is a(u) = t exp(-mt) L_t(u). -/
noncomputable section
open Finset IsingBand Real Filter
namespace WindingBand
variable {n M : ℕ} [NeZero n] {κ h ε η r : ℝ}
  {D : Dispersion n} {a : Offset → ℝ}

def prediction (n : ℕ) (a : Offset → ℝ) (w : Mom n) : ℝ :=
  (n:ℝ)^2*a (representative w)

/-- The cut estimate, support and angular bounds in position space,
and the pole estimate on the momentum grid. -/
structure Coefficient (κ h : ℝ) (M : ℕ) (D : Dispersion n)
    (t : ℕ) (a : Offset → ℝ) (ε : ℝ) : Prop where
  supported : ∀ z, z ∉ window M n → a z = 0
  angular : ∀ z ∈ window M n, Far n z → |a z| ≤ ε
  pole : ∀ q, ‖transform (physicalGrid n) (window M n) a q - (D.principal t q:ℂ)‖ ≤ ε
  cut : ∀ w, |deficit κ h t w - 2*prediction n a w| ≤ ε

def lossFactor (M : ℕ) := (2*(M:ℝ)+1)^2 + 1

omit [NeZero n] in
theorem loss_le (M : ℕ) (hn : 1 ≤ (n:ℝ)) :
    (n:ℝ)^2*((window M n).card+1) ≤ lossFactor M * (n:ℝ)^4 := by
  rw [window_card]
  have h₁ : 2*(M:ℝ)*n+1 ≤ (2*(M:ℝ)+1)*n := by linarith
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₃ := one_le_pow₀ (n:=2) hn
  refine (mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) (sq_nonneg (n:ℝ))).trans ?_
  unfold lossFactor
  exact le_of_eq (by ring)

omit [NeZero n] in
theorem inflate (M : ℕ) (hn : 1 ≤ (n:ℝ)) (he : 0 ≤ ε) :
    ε ≤ lossFactor M * (n:ℝ)^4 * ε := by
  have h₁ : 1 ≤ lossFactor M := by unfold lossFactor; linarith [sq_nonneg (2*(M:ℝ)+1)]
  exact le_mul_of_one_le_left he (one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ hn))

theorem Coefficient.compare {t : ℕ} (H : Coefficient κ h M D t a ε)
    (he : 0 ≤ ε) (hr : lossFactor M * (n:ℝ)^4 * ε ≤ r) :
    Comparison D κ h t (prediction n a) r := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  refine ⟨fun w => ((H.cut w).trans (inflate _ hn he)).trans hr,?_⟩
  intro w
  exact (weighted_grid _ _ _ _ he H.supported H.angular H.pole w).trans
    ((mul_le_mul_of_nonneg_right (loss_le M hn) he).trans hr)

variable {β m b d g C : ℝ} {k : ℕ} {F : ∀ n, Dispersion n}

/-- This alternative needs no angular integral and no quadrature
assumption. It uses the same two unshifted rectangular estimates. -/
def Coefficients (κ h m β C : ℝ) (k M : ℕ) (F : ∀ n, Dispersion n) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∃ a a',
    (0:Mom n) ∈ (F n).Q ∧ (F n).ω 0 = m ∧
    (∀ q ∈ (F n).Q, m ≤ (F n).ω q) ∧
    Coefficient κ h M (F n) n a (C*(n:ℝ)^k*rate β n) ∧
    Coefficient κ h M (F n) (2*n) a' (C*(n:ℝ)^k*rate β (2*n)) ∧
    |FieldTower.flux (2*(n:ℝ)^3) (FieldTower.first κ h n) (FieldTower.second κ h n)
      - 4*prediction n a 0| ≤ C*(n:ℝ)^k*rate β n ∧
    |FieldTower.flux (4*(n:ℝ)^3) (FieldTower.second κ h n) (FieldTower.base κ h (2*n))
      - 8*prediction n a 0| ≤ C*(n:ℝ)^k*rate β n

theorem Coefficients.to_estimates (H : Coefficients κ h m β C k M F) (hc : 0 ≤ C) :
    Asymptotics κ h m β (lossFactor M*C) (k+4) F := by
  filter_upwards [H] with n h₁
  intro _
  obtain ⟨a,a',h₀,hm,hmin,h,h',hr,hw⟩ := h₁
  have he (t) : 0 ≤ C*(n:ℝ)^k*rate β t :=
    mul_nonneg (by positivity) (rate_pos _ _).le
  have hi (t) : lossFactor M * (n:ℝ)^4 * (C*(n:ℝ)^k*rate β t) ≤
      lossFactor M*C*(n:ℝ)^(k+4)*rate β t := by rw [pow_add]; exact le_of_eq (by ring)
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hu := (inflate M hn (he n)).trans (hi n)
  exact ⟨prediction n a,prediction n a',⟨h₀,hm⟩,hmin,h.compare (he n) (hi n),
    h'.compare (he _) (hi _),hr.trans hu,hw.trans hu⟩

theorem spectrum_of_coefficients (hκ : 0 < κ) (hmd : m ≤ d) (hdg : d < g)
    (hgb : g < b) (hb : b < 2*m) (hβ : b < β) (hc : 0 ≤ C)
    (H : Coefficients κ h m β C k M F) :
    ∃ (s : ∀ n, Spectrum n) (l : ℕ → ℝ), ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      Result κ h m b d g (F n) (l n) (s n) :=
  spectrum_of_estimates hκ hmd hdg hgb hb hβ (H.to_estimates hc)

end WindingBand
#print axioms WindingBand.loss_le
#print axioms WindingBand.inflate
#print axioms WindingBand.Coefficient.compare
#print axioms WindingBand.Coefficients.to_estimates
#print axioms WindingBand.spectrum_of_coefficients
