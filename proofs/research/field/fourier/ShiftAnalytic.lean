import ShiftGrid
import ShiftStrict
import ShiftSeam

/-!
An interface to the analytic estimates in §§9–11. The comparison
functions I and J include the section area. In the application they
are integrals at lengths n and 2n on the *same* transverse section.
No regularity hypotheses beyond the two comparison estimates are
needed for the implications in this file.
-/
noncomputable section
open Finset IsingBand Filter Real
namespace WindingBand
variable {κ h b m r ε : ℝ} {n : ℕ} [NeZero n]

structure Dispersion (n : ℕ) where
  Q : Finset (Mom n)
  ω : Mom n → ℝ

variable (D : Dispersion n)

def Dispersion.principal (t : ℕ) (q : Mom n) : ℝ :=
  if q ∈ D.Q then rate (D.ω q) t else 0

omit [NeZero n] in
theorem Dispersion.twice :
    D.principal (2*n) = fun q => D.principal n q ^ 2 := by
  ext q
  unfold principal
  by_cases hq : q ∈ D.Q
  · simp only [ite_eq_left hq]
    exact (FieldTower.square _ _).1.trans (FieldTower.square _ _).2
  · simp [hq]

/-- Comparison of a doubled partition ratio to a real kernel I,
and comparison of that kernel to a grid sum. -/
structure Comparison (κ h : ℝ) (t : ℕ) (I : Mom n → ℝ) (ε : ℝ) : Prop where
  deficit_error : ∀ w, |deficit κ h t w - 2*I w| ≤ ε
  quadrature : ∀ w, ‖(I w : ℂ) - trig (physicalGrid n) (D.principal t) w‖ ≤ ε

variable {D} {I J : Mom n → ℝ}

theorem Comparison.match_grid {t : ℕ} (H : Comparison D κ h t I ε) (he : 9*ε ≤ r) :
    Matches κ h (physicalGrid n) t (D.principal t) r := by
  intro w
  have hi := dist_triangle (deficit κ h t w : ℂ) (2*(I w : ℂ))
    (2*trig (physicalGrid n) (D.principal t) w)
  simp only [dist_eq_norm] at hi
  rw [←mul_sub,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,
    ←Complex.ofReal_ofNat 2,←Complex.ofReal_mul,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at hi
  rw [Complex.ofReal_ofNat] at hi
  linarith only [he,hi,H.deficit_error w,H.quadrature w,abs_nonneg (deficit κ h t w - 2*I w)]

theorem Comparison.origin {t : ℕ} (H : Comparison D κ h t I ε) :
    |I 0 - ∑ q, D.principal t q| ≤ ε := by
  have hq := H.quadrature 0
  rwa [trig_zero,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hq

/-- The two unshifted rectangular comparisons use the same I(0),
scaled by their transverse areas. -/
structure Observations (κ h m : ℝ) (D : Dispersion n) (I J : Mom n → ℝ)
    (ε η : ℝ) : Prop where
  axis : (0 : Mom n) ∈ D.Q ∧ D.ω 0 = m
  minimum : ∀ q ∈ D.Q, m ≤ D.ω q
  depth : Comparison D κ h n I ε
  twice : Comparison D κ h (2*n) J η
  rect : |FieldTower.flux (2*(n:ℝ)^3) (FieldTower.first κ h n)
    (FieldTower.second κ h n) - 4*I 0| ≤ ε
  wide : |FieldTower.flux (4*(n:ℝ)^3) (FieldTower.second κ h n)
    (FieldTower.base κ h (2*n)) - 8*I 0| ≤ ε

theorem Observations.four {η : ℝ} (H : Observations κ h m D I J ε η)
    (he : 9*ε ≤ rate b n) (hf : 9*η ≤ (rate b n)^2) :
    FourBoxes κ h m b (physicalGrid n) (D.principal n) := by
  have hq := abs_le.mp H.depth.origin
  have hp := (abs_nonneg _).trans H.depth.origin
  refine ⟨?_,⟨0,?_⟩,H.depth.match_grid he,?_,?_,?_⟩
  · intro q
    unfold Dispersion.principal
    split
    · next h => exact ⟨(rate_pos _ _).le,rate_anti (H.minimum q h) n⟩
    · exact ⟨le_rfl,(rate_pos _ _).le⟩
  · simp [Dispersion.principal,H.axis.1,H.axis.2]
  · rw [← D.twice]
    exact H.twice.match_grid hf
  · rw [abs_le]
    constructor <;> linarith only [he,hq,hp,abs_le.mp H.rect]
  · rw [abs_le]
    constructor <;> linarith only [he,hq,abs_le.mp H.wide]

/-- A common positive exponential margin may be spent on any fixed
power of the section width in the two errors. -/
def Asymptotics (κ h m β C : ℝ) (k : ℕ) (F : ∀ n, Dispersion n) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∃ I J, Observations κ h m (F n) I J
    (C*(n:ℝ)^k*rate β n) (C*(n:ℝ)^k*rate β (2*n))

theorem Asymptotics.input {β C : ℝ} {k : ℕ} {F : ∀ n, Dispersion n}
    (H : Asymptotics κ h m β C k F) (hb : b < β) :
    Input κ h m b physicalGrid (fun n => (F n).principal n) := by
  filter_upwards [H,IsingTower.absorb (C:=9*C) hb k,
    IsingTower.absorb (C:=9*C) (show 2*b < 2*β by linarith) k] with n hn h₁ h₂
  intro _
  obtain ⟨I,J,h⟩ := hn
  apply h.four
  · simpa only [mul_assoc,IsingTower.scale,rate] using h₁
  · rw [← (FieldTower.square β n).1, (FieldTower.square b n).2] at h₂
    simpa only [mul_assoc,IsingTower.scale,rate] using h₂

end WindingBand
#print axioms WindingBand.Dispersion.twice
#print axioms WindingBand.Comparison.match_grid
#print axioms WindingBand.Comparison.origin
#print axioms WindingBand.Observations.four
#print axioms WindingBand.Asymptotics.input
