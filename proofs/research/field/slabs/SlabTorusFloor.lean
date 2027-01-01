import SlabTorusTrial

/-! An explicit upper bound on the finite-section gap from one free cube. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real IsingWind.Flat WindingBand IsingBand
open scoped Classical Fin.CommRing

theorem finite_section_gap {κ h : ℝ} {d m n : ℕ} [NeZero n]
    (hk : 0 ≤ κ) (hh : 0 ≤ h) (hd : 0 < d) (hm : d < m)
    (hn : 2*(2*m+1) < n) (hq : 0 < freeTrial κ h d m)
    {e : Grid n} {l : ℝ} {S : Spectrum n} (D : Data κ h e l S) :
    ∃ i ∈ S.modes, 0 < S.val i ∧ (∀ j ∈ S.modes, S.val j ≤ S.val i) ∧
      freeTrial κ h d m ≤ S.val i ^ d ∧
      -log (S.val i) ≤ -log (freeTrial κ h d m) / d := by
  let b := 1 - log (freeTrial κ h d m) / d
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hstep : exp (-b)^d < freeTrial κ h d m := by
    rw [←exp_nat_mul,←lt_log_iff_exp_lt hq]
    unfold b
    field_simp
    nlinarith
  obtain ⟨j,hj,hj'⟩ := finite_field_obstruction hk hh hd hm hn hstep D
  obtain ⟨i,hi,hmax⟩ := exists_max_image S.modes S.val ⟨j,hj⟩
  have hi' := ((exp_pos _).trans hj').trans_le (hmax j hj)
  have hl : freeTrial κ h d m ≤ S.val i ^ d := by
    by_contra! hlt
    have hlt' : exp (- -log (S.val i)) ^ d < freeTrial κ h d m := by
      rwa [neg_neg,exp_log hi']
    obtain ⟨k,hk',hu⟩ := finite_field_obstruction hk hh hd hm hn hlt' D
    rw [neg_neg,exp_log hi'] at hu
    exact hu.not_ge (hmax k hk')
  refine ⟨i,hi,hi',hmax,hl,?_⟩
  have hl' := Real.log_le_log hq hl
  rw [Real.log_pow] at hl'
  rw [le_div_iff₀ hd']
  linarith

open TilePressure (axis)

theorem axial_glb {κ h : ℝ} (hk : 0 < κ) (hh : 0 < h) :
    IsGLB {u : ℝ | ∃ d m : ℕ, 0 < d ∧ d < m ∧ 0 < freeTrial κ h d m ∧
      u = -log (freeTrial κ h d m) / d} (lengthRate hk hh.le (axis 0)) := by
  have he {q b : ℝ} {d : ℕ} (hd : 0 < d) (hq : 0 < q) :
      -log q / d < b ↔ exp (-b)^d < q := by
    rw [div_lt_iff₀ (by exact_mod_cast hd : 0 < (d:ℝ)),←exp_nat_mul,
      ←lt_log_iff_exp_lt hq]
    constructor <;> intro h' <;> linarith only [h']
  constructor
  · rintro u ⟨d,m,hd,hm,hq,rfl⟩
    by_contra! h'
    exact lt_irrefl _ ((trial_detects hk hh).mpr ⟨d,m,hd,hm,(he hd hq).mp h'⟩)
  intro b hb
  by_contra! h'
  obtain ⟨d,m,hd,hm,ha⟩ := (trial_detects hk hh).mp h'
  have hq : 0 < freeTrial κ h d m := lt_trans (by positivity) ha
  exact ((he hd hq).mpr ha).not_ge (hb ⟨d,m,hd,hm,hq,rfl⟩)

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.finite_section_gap
#print axioms FieldParity.Local.Zero.axial_glb
