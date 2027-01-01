import ShiftAnalytic

/-! Strongest consequence with all three energy thresholds explicit. -/
noncomputable section
open Finset IsingBand Real Filter
namespace WindingBand

variable {κ h m b d g : ℝ} {n : ℕ} [NeZero n]
  {e : Grid n} {A : Mom n → ℝ} {S : Spectrum n} {lam : ℝ}

def MassEstimate (m b : ℝ) (S : Spectrum n) : Prop :=
  ∃ i ∈ S.modes, (∀ j ∈ S.modes, S.val j ≤ S.val i) ∧
    |-log (S.val i) - m| ≤ 2*rate (b-m) n / n

theorem Conclusion.mass (H : Conclusion κ h b e A lam S)
    (B : FourBoxes κ h m b e A) (hsmall : 2*rate b n ≤ rate m n) :
    MassEstimate m b S := by
  obtain ⟨q,hq⟩ := B.axis
  obtain ⟨i,hi,he⟩ := exists_max_image S.modes S.val ⟨S.pick q,S.pick_mem q⟩
  refine ⟨i,hi,he,energy_error (H.data.interval i hi).1 le_rfl hsmall ?_⟩
  have hlo : S.rho q ^ n ≤ S.val i ^ n :=
    pow_le_pow_left₀ (S.nonneg _ (S.pick_mem q)) (he _ (S.pick_mem q)) _
  have hhi : S.val i ^ n ≤ S.rho (S.mom i) ^ n :=
    pow_le_pow_left₀ (S.nonneg _ hi) (S.largest i hi) _
  rw [abs_le]
  constructor
  · linarith only [hlo,hq,(abs_le.mp (H.leading q)).1]
  · linarith only [hhi,(B.band (S.mom i)).2,(abs_le.mp (H.leading (S.mom i))).2]

theorem below_iff {x : ℝ} (hx : 0 < x) : -log x < g ↔ exp (-g) < x := by
  rw [show -log x < g ↔ -g < log x by constructor <;> intro h <;> linarith,
    ← exp_lt_exp,exp_log hx]

/-- The energy cutoff d selects a neighborhood using the given
dispersion itself. The larger resolution threshold g governs uniqueness.
No condition on the dispersion outside Q is required. -/
structure Result (κ h m b d g : ℝ) (D : Dispersion n) (lam : ℝ) (S : Spectrum n) : Prop where
  pressure_modes : Conclusion κ h b (physicalGrid n) (D.principal n) lam S
  strict : ∀ i ∈ S.modes, 0 < S.val i ∧ S.val i < 1
  sparse : S.Sparse g
  axis : (0:Mom n) ∈ D.Q ∧ D.ω 0 = m
  isolated : ∀ q ∈ D.Q, D.ω q ≤ d →
    (∃! i, i ∈ S.modes ∧ S.mom i = q ∧ -log (S.val i) < g) ∧
    |-log (S.rho q) - D.ω q| ≤ 2*rate (b-d) n / n
  outside : ∀ q, q ∉ D.Q ∨ d ≤ D.ω q → FieldBand.moment S q n ≤ 2*rate d n
  mass : MassEstimate m b S

theorem spectrum_of_estimates {β C : ℝ} {k : ℕ} {F : ∀ n, Dispersion n}
    (hκ : 0 < κ) (hmd : m ≤ d) (hdg : d < g) (hgb : g < b)
    (hb : b < 2*m) (hβ : b < β) (H : Asymptotics κ h m β C k F) :
    ∃ (s : ∀ n, Spectrum n) (l : ℕ → ℝ), ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      Result κ h m b d g (F n) (l n) (s n) := by
  have hmb := hmd.trans_lt (hdg.trans hgb)
  have hi := H.input hβ
  obtain ⟨s,l,h₁⟩ := physical_branch hκ hmb hb hdg hgb hi
  refine ⟨s,l,?_⟩
  filter_upwards [h₁,H,hi,IsingTower.absorb (C:=2) hmb 0] with n hn h₂ h₃ hs
  intro _
  rw [pow_zero,mul_one] at hs
  obtain ⟨hp,he⟩ := hn
  obtain ⟨_,_,hobs⟩ := h₂
  have hu := hp.data.interval
  refine ⟨hp,hu,he.unique,hobs.axis,?_,?_,hp.mass h₃ hs⟩
  · intro q hq hω
    have hc : (F n).principal n q = rate ((F n).ω q) n := by
      simp [Dispersion.principal,hq]
    obtain ⟨⟨i,⟨hi,hm,hv⟩,hw⟩,ht⟩ := he.low q _ hc hω
    refine ⟨⟨i,⟨hi,hm,(below_iff (hu _ hi).1).mpr hv⟩,?_⟩,ht⟩
    rintro j ⟨hj,hq',hv'⟩
    exact hw j ⟨hj,hq',(below_iff (hu _ hj).1).mp hv'⟩
  · intro q hq
    apply he.high
    unfold Dispersion.principal
    split
    · next hmem => exact rate_anti (hq.resolve_left (not_not.mpr hmem)) _
    · exact (rate_pos _ _).le

end WindingBand
#print axioms WindingBand.Conclusion.mass
#print axioms WindingBand.below_iff
#print axioms WindingBand.spectrum_of_estimates
