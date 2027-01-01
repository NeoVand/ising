import ShiftModes
open Finset Spin IsingBand FieldBand
noncomputable section
namespace WindingBand
variable {n : ℕ} [NeZero n] {κ h : ℝ}

/-- A certified spectral list for the physical spin transfer at side n.
No gap, size bound, or estimate on spin observations is postulated. -/
def Data (κ h : ℝ) (e : Grid n) (lam : ℝ) (S : Spectrum n) : Prop :=
  ∃ (v μ : Fn (Mom n)) (D : Decomposition S (transition (Mat n κ h) v)),
    (∀ x, 0 < v x) ∧ 0 < lam ∧
    (∀ x, evolve (Mat n κ h) v x = lam*v x) ∧
    StationaryForm (Mat n κ h) v μ ∧ Complete D ∧ D.χ = fun q x => e q x

theorem data_exists (hn : 3 ≤ n) (hκ : 0 < κ) (h : ℝ) (e : Grid n) :
    ∃ lam S, Data κ h e lam S := by
  obtain ⟨v,μ,lam,S,D,hv,hl,he,H,hd,hχ⟩ := basis e hn hκ h
  exact ⟨lam,S,v,μ,D,hv,hl,he,H,hd,hχ⟩

namespace Data
variable {e : Grid n} {lam : ℝ} {S : Spectrum n} (H : Data κ h e lam S)
include H

theorem pos : 0 < lam := by
  obtain ⟨_,_,_,_,hl,_⟩ := H
  exact hl

theorem Z (t : ℕ) :
    periodicZ (Mat n κ h) t = lam^t * (1 + S.trace t) := by
  obtain ⟨_,_,_,hv,hl,he,hc,hd,_⟩ := H
  exact periodic_trace hc hv he hl hd t

theorem pressure :
    (n:ℝ)^3 * (cubePressure n κ h - cylinderPressure n lam) =
      Real.log (1+S.trace n) := by
  have hz : 0 < 1 + S.trace n := by linarith [S.trace_nonneg n]
  have hh : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  change (n:ℝ)^3 * (Real.log (periodicZ (Mat n κ h) n)/(n:ℝ)^3 - _) = _
  rw [cylinderPressure,H.Z,Real.log_mul (pow_pos H.pos _).ne' hz.ne',Real.log_pow]
  field_simp
  ring

theorem trace_size (t : ℕ) :
    1 + S.trace t ≤ Fintype.card (Finset (Mom n)) := by
  have hp : ∀ x y, 0 < Mat n κ h x y := fun _ _ => Real.exp_pos _
  have hZ := H.Z t
  obtain ⟨v,_,_,hv,hl,he,_⟩ := H
  have he' (x) : strip (Mat n κ h) t x x ≤ lam^t := by
    apply (mul_le_mul_iff_left₀ (hv x)).mp
    rw [← IsingShort.eigen_strip he]
    apply single_le_sum (f := fun y => strip (Mat n κ h) t x y * v y) _ (mem_univ x)
    intro y _
    apply mul_nonneg _ (hv y).le
    cases t with
    | zero => simp [strip]; split <;> simp
    | succ k => exact (IsingShort.strip_positive hp k x y).le
  apply (mul_le_mul_iff_right₀ (pow_pos hl t)).mp
  rw [← hZ]
  refine (sum_le_sum (s:=univ) (fun x _ => he' x)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

theorem le_one (i : S.Mode) (hi : i ∈ S.modes) : S.val i ≤ 1 := by
  by_contra! hh
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (Fintype.card (Finset (Mom n)):ℝ) hh
  have hv : S.val i ^ t ≤ S.trace t :=
    single_le_sum (f:=fun j => S.val j ^ t) (fun j hj => pow_nonneg (S.nonneg j hj) _) hi
  linarith [H.trace_size t]

theorem trace_doubling (t : ℕ) : S.trace (2*t) ≤ S.trace t := by
  apply sum_le_sum
  intro i hi
  exact pow_le_pow_of_le_one (S.nonneg i hi) (H.le_one _ hi) (by omega)

end Data

omit [NeZero n] in
theorem trace_square (S : Spectrum n) (t : ℕ) : S.trace (2*t) ≤ (S.trace t)^2 := by
  rw [sq, Spectrum.trace, Spectrum.trace, sum_mul]
  apply sum_le_sum
  intro i hi
  rw [two_mul, pow_add]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (f:=fun j => S.val j ^ t) (fun j hj => pow_nonneg (S.nonneg j hj) _) hi)
    (pow_nonneg (S.nonneg i hi) _)
end WindingBand
#print axioms WindingBand.data_exists
#print axioms WindingBand.Data.Z
#print axioms WindingBand.Data.pressure
#print axioms WindingBand.Data.trace_size
#print axioms WindingBand.Data.le_one
#print axioms WindingBand.Data.trace_doubling
#print axioms WindingBand.trace_square
