import CloseFlatFold

/-! Use the same shell for both sides of the spectral enclosure as
soon as one translated free cube fits in the transverse section. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical

open FieldTower WindingBand IsingBand
open TilePressure (axis)
variable {κ b : ℝ} {r n : ℕ} [NeZero n] {e : Grid n} {l : ℝ} {S : Spectrum n}

theorem into_torus_shell (hk : 0 < κ) (hn : 2*(r+2) < n) (D : Data κ 0 e l S)
    (hb : shellEstimate κ r + shellWidth r < b) :
    ∃ i ∈ S.modes, exp (-b) < S.val i := by
  let F := ∑ z ∈ shell r, test κ r z
  have h : (24*((r:ℝ)+1)^2+2) * exp (-b)^(r+1) < F := by
    rw [←exp_nat_mul,←log_lt_log_iff (by positivity) (show 0 < F from shell_positive hk r),
      log_mul (by positivity) (exp_pos _).ne',log_exp]
    rw [shellEstimate,shellWidth,←add_div,div_lt_iff₀ (by positivity)] at hb
    unfold F
    push_cast
    linarith
  have hz : ∃ z ∈ shell r, exp (-b)^(r+1) < test κ r z := by
    by_contra! hc
    have ht := sum_le_sum hc
    rw [sum_const,nsmul_eq_mul,shell_card] at ht
    push_cast at ht
    exact h.not_ge ht
  obtain ⟨z,hz,hu⟩ := hz
  exact torus_fold_rate hk hn hz hu D

/-- A single free cube encloses the largest excited transfer ratio
at all widths beyond twice its radius, and also the bulk mass. -/
theorem torus_bracket (hk : 0 < κ) (hn : 2*(r+2) < n) (D : Data κ 0 e l S) :
    ∃ i ∈ S.modes, 0 < S.val i ∧ (∀ j ∈ S.modes, S.val j ≤ S.val i) ∧
      shellEstimate κ r ≤ -log (S.val i) ∧
      -log (S.val i) ≤ shellEstimate κ r + shellWidth r := by
  let u := shellEstimate κ r + shellWidth r
  obtain ⟨z,hz,hu⟩ := into_torus_shell hk hn D (show shellEstimate κ r + shellWidth r < u+1 by
    unfold u; linarith)
  obtain ⟨i,hi,hm⟩ := exists_max_image S.modes S.val ⟨z,hz⟩
  have hp := ((exp_pos _).trans hu).trans_le (hm z hz)
  refine ⟨i,hi,hp,hm,?_,?_⟩
  · have he := log_le_log hp (from_shell hk (show 2*(r+2) < n by omega) D i hi)
    rw [log_exp] at he
    linarith only [he]
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := exists_between h
  obtain ⟨j,hj,ht⟩ := into_torus_shell hk hn D hb
  have he := log_lt_log (exp_pos _) (ht.trans_le (hm j hj))
  rw [log_exp] at he
  linarith

theorem torus_gap_window (hk : 0 < κ) (hn : 2*(r+2) < n) (D : Data κ 0 e l S) :
    ∃ i ∈ S.modes, 0 < S.val i ∧ (∀ j ∈ S.modes, S.val j ≤ S.val i) ∧
      |-log (S.val i) - axial hk| ≤ shellWidth r := by
  obtain ⟨i,hi,hp,hm,hl,hu⟩ := torus_bracket hk hn D
  obtain ⟨h₁,h₂⟩ := shell_interval hk r
  refine ⟨i,hi,hp,hm,?_⟩
  unfold axial
  rw [abs_le]
  constructor <;> linarith only [hl,hu,h₁,h₂]

omit [NeZero n] in
theorem torus_pressure_floor (hk : 0 < κ) (hn : 2*(r+2) < n) :
    exp (-(shellEstimate κ r + shellWidth r)*n) / (8*(n:ℝ)^3) ≤
      base κ 0 n - FieldTower.bulk κ 0 := by
  have : NeZero n := ⟨by omega⟩
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨l,S,D⟩ := data_exists (by omega : 3 ≤ n) hk 0 (physicalGrid n)
  obtain ⟨i,hi,hv,_,_,hu⟩ := torus_bracket hk hn D
  have h : exp (-(shellEstimate κ r + shellWidth r)) ≤ S.val i :=
    (exp_le_exp.mpr (by linarith only [hu] : -(shellEstimate κ r + shellWidth r) ≤
      log (S.val i))).trans_eq (exp_log hv)
  rw [div_le_iff₀ (by positivity),mul_comm _ (n:ℝ),exp_nat_mul,mul_comm _ (8*_)]
  exact (pow_le_pow_left₀ (exp_pos _).le h n).trans (pays_pressure D (all_first hk (by omega)) i hi)

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.torus_bracket
#print axioms FieldParity.Local.Zero.torus_gap_window
#print axioms FieldParity.Local.Zero.torus_pressure_floor
