import ZeroBracket
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open WindingBand IsingBand
variable {κ : ℝ} {n r : ℕ} [NeZero n] {e : Grid n} {l : ℝ} {S : Spectrum n}

/-- A single free cube encloses the largest excited transfer ratio
at all widths beyond four times its radius, and also the bulk mass. -/
theorem bracket (hk : 0 < κ) (hn : 2*(2*(r+1)+1) < n) (D : Data κ 0 e l S) :
    ∃ i ∈ S.modes, 0 < S.val i ∧ (∀ j ∈ S.modes, S.val j ≤ S.val i) ∧
      shellEstimate κ r ≤ -log (S.val i) ∧
      -log (S.val i) ≤ shellEstimate κ r + shellWidth r := by
  let u := shellEstimate κ r + shellWidth r
  obtain ⟨z,hz,hu⟩ := into_shell hk hn D (show shellEstimate κ r + shellWidth r < u+1 by
    unfold u; linarith)
  obtain ⟨i,hi,hm⟩ := exists_max_image S.modes S.val ⟨z,hz⟩
  have hp := ((exp_pos _).trans hu).trans_le (hm z hz)
  refine ⟨i,hi,hp,hm,?_,?_⟩
  · have he := log_le_log hp (from_shell hk (show 2*(r+2) < n by omega) D i hi)
    rw [log_exp] at he
    linarith only [he]
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := exists_between h
  obtain ⟨j,hj,ht⟩ := into_shell hk hn D hb
  have he := log_lt_log (exp_pos _) (ht.trans_le (hm j hj))
  rw [log_exp] at he
  linarith

theorem gap_window (hk : 0 < κ) (hn : 2*(2*(r+1)+1) < n) (D : Data κ 0 e l S) :
    ∃ i ∈ S.modes, 0 < S.val i ∧ (∀ j ∈ S.modes, S.val j ≤ S.val i) ∧
      |-log (S.val i) - axial hk| ≤ shellWidth r := by
  obtain ⟨i,hi,hp,hm,hl,hu⟩ := bracket hk hn D
  obtain ⟨h₁,h₂⟩ := shell_interval hk r
  refine ⟨i,hi,hp,hm,?_⟩
  unfold axial
  rw [abs_le]
  constructor <;> linarith only [hl,hu,h₁,h₂]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.bracket
#print axioms FieldParity.Local.Zero.gap_window
