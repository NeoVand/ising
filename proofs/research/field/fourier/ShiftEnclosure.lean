import ShiftOrigin
import MomentSector

/-! Enclosing the finite-size band estimator directly from shifted
spin sums. Only the final bulk comparison uses an asymptotic estimate. -/
noncomputable section
open Finset Spin IsingBand FieldBand MomentInterval Real
namespace WindingBand
variable {κ h lam b : ℝ} {n : ℕ} [NeZero n] {S : Spectrum n}

/-- The only raw data are physical spin sums. The full complex
coefficient is proved real by Data.fourier_partition below. -/
def coefficient (κ h : ℝ) (q : Mom n) (t : ℕ) : ℂ :=
  (∑ w, physicalGrid n q w * (shiftedZ κ h t w : ℂ)) / (n:ℂ)^2

def measured (κ h : ℝ) (q : Mom n) (t : ℕ) : ℝ :=
  (coefficient κ h q t).re

theorem coefficient_spin_sum (hn : 3 ≤ n) (t : ℕ) [NeZero t] (q : Mom n) :
    coefficient κ h q t =
      (∑ w, physicalGrid n q w *
        ((∑ s : TransferBridge.Layers t n, exp (spinEnergy κ h w s) : ℝ) : ℂ)) / (n:ℂ)^2 := by
  simp only [coefficient,spin_sum hn]

theorem complete_sum (S : Spectrum n) (lam : ℝ) (t : ℕ) (w : Mom n) :
    trig (physicalGrid n) (fun q => Z S lam q t) w =
      (lam:ℂ)^t * (1 + trig (physicalGrid n) (fun q => moment S q t) w) := by
  have he : physicalGrid n 0 (-w) = 1 := by rw [physicalGrid_shift]; simp [dot]
  simp only [trig,Z,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_add]
  simp_rw [mul_left_comm _ ((lam:ℂ)^t), ← mul_sum, mul_add,sum_add_distrib]
  simp [delta,apply_ite,he]
  ring

variable (H : Data κ h (physicalGrid n) lam S)
include H in
theorem Data.fourier_partition (q : Mom n) (t : ℕ) :
    coefficient κ h q t = (MomentInterval.Z S lam q t : ℂ) := by
  have hn : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  obtain ⟨_,_,_,hv,hl,he,hc,hd,hχ⟩ := H
  have hh (w : Mom n) : (shiftedZ κ h t w : ℂ) =
      trig (physicalGrid n) (fun p => MomentInterval.Z S lam p t) w := by
    rw [complete_sum,twisted_partition hc hv he hl hd (physicalGrid n) hχ]
  unfold coefficient
  simp_rw [hh]
  rw [invert,div_eq_iff (pow_ne_zero 2 hn),mul_comm _ ((n:ℂ)^2)]
  simp [Mom,sq]

include H in
theorem Data.measured_eq : measured (n:=n) κ h = MomentInterval.Z S lam := by
  funext q t
  simp [measured,H.fourier_partition]

include H in
theorem Data.measured_pos (q : Mom n) (t : ℕ) :
    0 < measured κ h q t := by
  have hh : 0 < moment S q t := by
    apply sum_pos _ ⟨S.pick q,in_sector S q⟩
    exact fun i hi => pow_pos (H.interval i (mem_filter.mp hi).1).1 t
  have hq : 0 ≤ delta q := by unfold delta; split <;> norm_num
  rw [H.measured_eq]
  exact mul_pos (pow_pos H.pos _) (add_pos_of_pos_of_nonneg hh hq)

include H in
theorem Data.sector_enclosure (q : Mom n) :
    lower (measured κ h) q ≤ S.rho q ^ n ∧ S.rho q ^ n ≤ upper (measured κ h) q := by
  rw [H.measured_eq]
  exact sector_interval S H.pos H.le_one q

include H in
theorem Data.enclosure :
    let p := cylinderPressure n lam - 2*S.band n/(n:ℝ)^3
    floorP (measured (n:=n) κ h) ≤ p ∧ p ≤ ceilingP (measured (n:=n) κ h) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have he : cylinderPressure n lam - 2*S.band n/(n:ℝ)^3 =
      (log (lam^n) - 2*S.band n)/(n:ℝ)^3 := by
    rw [cylinderPressure,log_pow]
    field_simp
  dsimp only
  rw [H.measured_eq,he]
  exact MomentInterval.interval S H.pos H.le_one

theorem physical_enclosure (hn : 3 ≤ n) (hκ : 0 < κ) (h : ℝ) :
    ∃ (lam : ℝ) (S : Spectrum n), Data κ h (physicalGrid n) lam S ∧
      (let p := cylinderPressure n lam - 2*S.band n/(n:ℝ)^3
       floorP (measured (n:=n) κ h) ≤ p ∧ p ≤ ceilingP (measured (n:=n) κ h)) := by
  obtain ⟨lam,S,H⟩ := data_exists hn hκ h (physicalGrid n)
  exact ⟨lam,S,H,H.enclosure⟩

theorem Conclusion.bulk_enclosure {A : Mom n → ℝ}
    (H : Conclusion κ h b (physicalGrid n) A lam S) :
    floorP (measured (n:=n) κ h) - 8*rate b n/n ≤ FieldTower.bulk κ h ∧
    FieldTower.bulk κ h ≤ ceilingP (measured (n:=n) κ h) + 8*rate b n/n := by
  obtain ⟨hl,hu⟩ := H.data.enclosure
  constructor <;> linarith only [hl,hu,abs_le.mp H.estimate]

/-- A bulk interval with no spectral data in either bound, under the
analytic input used in the band theorem. -/
theorem bulk_from_deficits {m : ℝ} {L : ∀ n, Mom n → ℝ}
    (hκ : 0 < κ) (hmb : m < b) (hb : b < 2*m)
    (B : Input κ h m b physicalGrid L) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ [NeZero n],
      floorP (measured (n:=n) κ h) - 8*rate b n/n ≤ FieldTower.bulk κ h ∧
      FieldTower.bulk κ h ≤ ceilingP (measured (n:=n) κ h) + 8*rate b n/n := by
  obtain ⟨s,l,H⟩ := from_deficits hκ hmb hb B
  filter_upwards [H] with n hn
  intro _
  exact Conclusion.bulk_enclosure hn

end WindingBand
#print axioms WindingBand.coefficient_spin_sum
#print axioms WindingBand.complete_sum
#print axioms WindingBand.Data.fourier_partition
#print axioms WindingBand.Data.measured_eq
#print axioms WindingBand.Data.measured_pos
#print axioms WindingBand.Data.sector_enclosure
#print axioms WindingBand.Data.enclosure
#print axioms WindingBand.physical_enclosure
#print axioms WindingBand.Conclusion.bulk_enclosure
#print axioms WindingBand.bulk_from_deficits
