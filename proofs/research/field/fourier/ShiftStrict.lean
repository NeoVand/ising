import ShiftPerron

/-! Every mode of the physical centered spectrum has ratio strictly
between zero and one. This is independent of the shifted estimates. -/
noncomputable section
open Finset Spin IsingBand
namespace WindingBand
variable {T : Type} [Fintype T] [DecidableEq T] {v μ : Fn T}
  {W : Finset T → Finset T → ℝ} {r : ℝ}

theorem real_mode (H : StationaryForm W v μ) {x : Space T}
    (hx : x ≠ 0) (he : transition W v x = r • x) :
    ∃ f, f ≠ 0 ∧ zeroMean μ f ∧ expect W v f = r • f := by
  obtain ⟨f,g,hf,hg,h⟩ := split_exists H x
  subst x
  obtain ⟨pf,zf⟩ := packed_invariant H hf
  obtain ⟨pg,zg⟩ := packed_invariant H hg
  have hh : pairC (expect W v f) (expect W v g) = pairC (r • f) (r • g) := by
    unfold pairC joinC
    rw [pf,pg,← map_smul,←map_add]
    change transition W v (pairC f g) = _
    rw [he,pairC,joinC,smul_add,map_smul,map_smul,smul_comm r]
  obtain ⟨h₁,h₂⟩ := split_unique H zf zg (zm_smul r hf) (zm_smul r hg) hh
  by_cases h0 : f = 0
  · refine ⟨g,?_,hg,h₂⟩
    rintro rfl
    exact hx (by simp [h0,pairC,joinC])
  · exact ⟨f,h0,hf,h₁⟩

theorem ratio_interval (H : StationaryForm W v μ) (hp : ∀ x y, 0 < W x y) (hv : ∀ x, 0 < v x)
    {x : Space T} (hx : x ≠ 0) (he : transition W v x = r • x) : 0 < r ∧ r < 1 := by
  obtain ⟨f,hf,hz,hf'⟩ := real_mode H hx he
  obtain ⟨B⟩ := comparable ∅ hp
  constructor
  · have hu := H.strict f hf
    rw [hf'] at hu
    by_contra! hr
    apply (not_le.mpr hu)
    apply sum_nonpos
    intro j _
    change μ j * f j * (r * f j) ≤ 0
    rw [show μ j * f j * (r * f j) = r*(μ j*(f j)^2) by ring]
    exact mul_nonpos_of_nonpos_of_nonneg hr (mul_nonneg (H.pos _).le (sq_nonneg _))
  · apply eigen_lt_one (kernel_pos B hv) H.prob _ (f:=f) (fun j => congrFun hf' j)
    by_contra! h
    have hm : 0 < ∑ j, μ j := sum_pos (fun _ _ => H.pos _) univ_nonempty
    apply hf
    funext j
    unfold zeroMean at hz
    simp_rw [fun i => h i j, ← sum_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left hm.ne'

theorem Data.interval {n : ℕ} [NeZero n] {κ h lam : ℝ} {e : Grid n} {S : Spectrum n}
    (H : Data κ h e lam S) (i : S.Mode) (hi : i ∈ S.modes) :
    0 < S.val i ∧ S.val i < 1 := by
  obtain ⟨v,μ,D,hv,_,_,hc,_⟩ := H
  exact ratio_interval hc (fun _ _ => Real.exp_pos _) hv (D.nonzero _ hi) (D.eig _ hi)

end WindingBand
#print axioms WindingBand.real_mode
#print axioms WindingBand.ratio_interval
#print axioms WindingBand.Data.interval
