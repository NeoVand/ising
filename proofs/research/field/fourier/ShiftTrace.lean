import ShiftBasis

/-!
Insert the translation on the centered quotient by constants before
tracing. The sign convention corresponds to axial period (w,t) and an
endpoint move w. The physical Perron factors cancel exactly.
-/
open Finset Spin IsingBand
noncomputable section
namespace WindingBand
variable {n : ℕ} [NeZero n] {κ h : ℝ}
  {v μ : Fn (Mom n)} {lam : ℝ}

/-- Transfer spin sum with endpoint spins translated by w. -/
def shiftedZ (κ h : ℝ) (t : ℕ) (w : Mom n) : ℝ :=
  ∑ X, strip (Mat n κ h) t X (move w X)

theorem move_zero (X : Finset (Mom n)) : move 0 X = X := by
  ext x
  simp [move,mem_map_equiv]
  rfl

theorem move_neg (w : Mom n) (X : Finset (Mom n)) : move (-w) (move w X) = X := by
  ext x
  simp [move,mem_map_equiv]

theorem unshifted (κ h : ℝ) (t : ℕ) :
    shiftedZ κ h t (0 : Mom n) = periodicZ (Mat n κ h) t := by
  simp only [shiftedZ,move_zero,periodicZ]

theorem shiftedZ_rotate (κ h : ℝ) (t : ℕ) (w : Mom n) :
    shiftedZ κ h t w = ∑ X, strip (Mat n κ h) t (move (-w) X) X := by
  apply Fintype.sum_equiv (move w)
  intro X
  rw [move_neg]

theorem invariant (hv : ∀ x, 0 < v x)
    (he : ∀ x, evolve (Mat n κ h) v x = lam*v x)
    (hl : 0 < lam) (w : Mom n) (X) : v (move w X) = v X := by
  have hs := kernel_move hv he w ∅ X
  have h0 : move w ∅ = ∅ := by simp [move]
  unfold kernel at hs
  unfold Mat at he
  rw [step_move,h0,he] at hs
  exact mul_left_cancel₀ (Real.exp_pos _).ne' (div_left_inj' (mul_pos hl (hv ∅)).ne' |>.mp hs)

def R (u : Mom n) : Space (Mom n) →ₗ[ℂ] Space (Mom n) where
  toFun := shifted u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_pack (u : Mom n) (f : Fn (Mom n)) :
    R u (pack f) = pack (f ∘ move u) := by
  apply PiLp.ext
  intro i
  change pack f (shift u i) = pack _ i
  rw [pack_apply,pack_apply]
  change ((coef f (move u i.val) * cost (shift u i).val : ℝ) : ℂ) = _
  rw [coef_move u (f ∘ move u) f (fun X => rfl) i.val, cost,cost,shift_card]

theorem twisted_markov {W : Finset (Mom n) → Finset (Mom n) → ℝ}
    (H : StationaryForm W v μ) (t : ℕ) (u : Mom n) :
    LinearMap.trace ℂ _ ((R u).comp (transition W v ^ t)) =
      ((∑ X, (expect W v ^ t) (Pi.single X 1) (move u X) : ℝ) : ℂ) - 1 := by
  let A := (R u).comp (transition W v ^ t)
  have hre : A = (A.comp insertC).comp anchoredC := by
    ext x : 1
    simp [retractC H]
  have hc : ∑ X, (expect W v ^ t) (Pi.single X 1) (move u ∅) = 1 := by
    have hs : ∑ X, Pi.single X (1:ℝ) = K (T := Mom n) 1 := by
      funext Y
      simp [Finset.sum_apply, Pi.single_apply,K]
    have hm : (expect W v ^ t) (K 1) = K 1 := by
      clear hre A
      induction t with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih]
        funext X
        change (∑ y, kernel W v X y * 1) = 1
        simp [H.prob]
    have hh := congrFun (congrArg (expect W v ^ t) hs) (move u ∅)
    rw [map_sum,Finset.sum_apply,hm] at hh
    exact hh
  change LinearMap.trace ℂ _ A = _
  rw [hre, LinearMap.trace_comp_comm', LinearMap.trace_eq_matrix_trace ℂ
    (Pi.basisFun ℂ (Finset (Mom n))), Matrix.trace]
  have h1 : (1:ℂ) = ((∑ X, (expect W v ^ t) (Pi.single X 1) (move u ∅) : ℝ) : ℂ) := by
    rw [hc]; simp
  rw [h1, ← Complex.ofReal_sub, ← sum_sub_distrib, Complex.ofReal_sum]
  refine sum_congr rfl fun X _ => ?_
  have h2 : (Pi.single X (1:ℂ) : Finset (Mom n) → ℂ) =
      fun Y => (((Pi.single X (1:ℝ) : Fn (Mom n)) Y : ℝ) : ℂ) := by
    funext Y; by_cases hh : Y = X <;> simp [hh]
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply,
    h2,LinearMap.comp_apply,LinearMap.comp_apply,insert_pack]
  unfold A
  rw [LinearMap.comp_apply, packed_power H, shift_pack, anchor_pack]
  rfl
end WindingBand
#print axioms WindingBand.unshifted
#print axioms WindingBand.invariant
#print axioms WindingBand.shift_pack
#print axioms WindingBand.twisted_markov
