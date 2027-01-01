import ShiftTrace
import FieldRecovery

/-!
The transfer with a translated seam and its spectrum. All modes are
counted with multiplicity. The Perron eigenvalue gives a single 1.
-/
open Finset Spin IsingBand FieldBand
noncomputable section
namespace WindingBand
variable {n : ℕ} [NeZero n] {κ h : ℝ}
  {v μ : Fn (Mom n)} {lam : ℝ}

def trig (e : Grid n) (L : Mom n → ℝ) (w : Mom n) : ℂ :=
  ∑ q, e q (-w) * (L q : ℂ)

theorem trig_zero (e : Grid n) (L : Mom n → ℝ) :
    trig e L 0 = ((∑ q, L q : ℝ) : ℂ) := by
  simp [trig, AddChar.map_zero_eq_one]

theorem regroup (e : Grid n) (S : Spectrum n) (t : ℕ) (w : Mom n) :
    trig e (fun q => moment S q t) w =
      ∑ i ∈ S.modes, e (S.mom i) (-w) * (S.val i : ℂ)^t := by
  classical
  simp only [trig,FieldBand.moment,FieldBand.sector,sum_filter,Complex.ofReal_sum,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp [apply_ite]

theorem twisted_modes {S : Spectrum n}
    {A : Space (Mom n) →ₗ[ℂ] Space (Mom n)} {D : Decomposition S A}
    (hd : Complete D) (e : Grid n) (he : D.χ = fun q x => e q x) (t : ℕ) (w : Mom n) :
    LinearMap.trace ℂ _ ((R (-w)).comp (A^t)) = trig e (fun q => moment S q t) w := by
  classical
  let v : S.modes → Space (Mom n) := fun i => D.vec i
  have li : LinearIndependent ℂ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg j
    let f := fun i => if h : i ∈ S.modes then g ⟨i,h⟩ else 0
    have hx : ∑ i ∈ S.modes, f i • D.vec i = 0 := by
      rw [← sum_attach]
      simpa [f,v] using hg
    simpa [f] using hd.1 f hx _ j.2
  have sp : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro x _
    obtain ⟨c,hc⟩ := hd.2 x
    rw [← sum_attach] at hc
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨fun i => c i,hc.symm⟩
  let b := Module.Basis.mk li sp
  have hv (i : S.modes) : (A^t) (b i) = (S.val i : ℂ)^t • b i := by
    have h : A (b i) = (S.val i : ℂ) • b i := by
      rw [Complex.coe_smul,show b i = v i from Module.Basis.mk_apply li sp i]
      exact D.eig i i.2
    induction t with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, h, smul_smul, pow_succ]
  have hw (i : S.modes) : R (-w) (b i) = e (S.mom i) (-w) • b i := by
    rw [show b i = v i from Module.Basis.mk_apply li sp i]
    have hs := D.sector i i.2
    rw [he] at hs
    exact PiLp.ext (hs (-w))
  rw [LinearMap.trace_eq_matrix_trace ℂ b,Matrix.trace,regroup,← sum_attach S.modes]
  refine sum_congr rfl fun i _ => ?_
  simp [Matrix.diag_apply,LinearMap.toMatrix_apply,hv,hw,mul_comm]

theorem twisted_partition (H : StationaryForm (Mat n κ h) v μ)
    (hv : ∀ x, 0 < v x) (he : ∀ x, evolve (Mat n κ h) v x = lam*v x)
    (hl : 0 < lam) {S : Spectrum n} {D : Decomposition S (transition (Mat n κ h) v)}
    (hd : Complete D) (e : Grid n) (hχ : D.χ = fun q x => e q x) (t : ℕ) (w : Mom n) :
    (shiftedZ κ h t w : ℂ) =
      (lam:ℂ)^t * (1 + trig e (fun q => moment S q t) w) := by
  rw [← twisted_modes hd e hχ, twisted_markov H,add_sub_cancel,← Complex.ofReal_pow,
    ← Complex.ofReal_mul,shiftedZ_rotate,mul_sum]
  congr 1
  refine sum_congr rfl fun X _ => ?_
  apply mul_right_cancel₀ (hv X).ne'
  rw [strip_weight hv he hl, invariant hv he hl]
  ring

end WindingBand
#print axioms WindingBand.regroup
#print axioms WindingBand.twisted_modes
#print axioms WindingBand.twisted_partition
