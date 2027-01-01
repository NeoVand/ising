import SpinIsing
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Spectrum
open Finset IsingBand
noncomputable section
namespace Spin

/-! # Sector bases by restriction to the character spaces
The norm used in the operator bound is ℓ¹. The self-adjoint realization
may have a completely different norm, with no condition-number bound. -/

section Group
variable {T : Type} [Fintype T] [DecidableEq T] [AddCommGroup T]

theorem wave_inSector {χ : T → ℂ} (hc : ∀ a b, χ (a+b) = χ a * χ b) :
    InSector χ (wave χ) := by
  intro t i
  let pr := PiLp.projₗ 1 (𝕜 := ℂ) (fun _ : Idx T => ℂ)
  change pr (shift t i) (wave χ) = χ t * pr i (wave χ)
  rw [wave, map_sum, map_sum, mul_sum]
  symm
  refine sum_equiv (Equiv.addLeft t) (by simp) fun j _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, show Equiv.addLeft t j = t+j from rfl,
    hc, ← mul_assoc]
  congr 1
  let k : Idx T := ⟨{j},singleton_ne_empty _⟩
  have he : (shift t k).1 = {t+j} := by
    change ({j} : Finset T).map (Equiv.addLeft t).toEmbedding = _
    simp
  change (pack (hit k.1)) i = (pack (hit {t+j})) (shift t i)
  rw [← he, pack_hit, pack_hit]
  simp [cost,shift_card]

theorem char_unique {χ ψ : T → ℂ} {x : Space T} (hne : x ≠ 0)
    (hx : InSector χ x) (hy : InSector ψ x) : χ = ψ := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hne (PiLp.ext h)
  funext t
  exact mul_right_cancel₀ hi ((hx t i).symm.trans (hy t i))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]

def charSpace (L : Space T ≃ₗ[ℂ] E) (χ : T → ℂ) : Submodule ℂ E where
  carrier := { y | InSector χ (L.symm y) }
  zero_mem' := by intro t i; simp
  add_mem' := by
    intro x y hx hy t i
    change InSector χ (L.symm x) at hx
    change InSector χ (L.symm y) at hy
    simp only [map_add, PiLp.add_apply, hx t i, hy t i, mul_add]
  smul_mem' := by
    intro a x hx t i
    change InSector χ (L.symm x) at hx
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul, hx t i]
    ring

structure Block (A : Space T →ₗ[ℂ] Space T) (χ : T → ℂ) where
  dim : ℕ
  vec : Fin dim → Space T
  val : Fin dim → ℝ
  nonzero : ∀ i, vec i ≠ 0
  independent : LinearIndependent ℂ vec
  eig : ∀ i, A (vec i) = val i • vec i
  sector : ∀ i, InSector χ (vec i)
  expand : ∀ x, InSector χ x → ∃ c : Fin dim → ℂ, x = ∑ i, c i • vec i

omit [Fintype T] [DecidableEq T] in
theorem block_exists {A : Space T →ₗ[ℂ] Space T} (L : Space T ≃ₗ[ℂ] E)
    {B : E →ₗ[ℂ] E} (hB : B.IsSymmetric) (hL : ∀ x, L (A x) = B (L x))
    (χ : T → ℂ) (hi : ∀ x, InSector χ x → InSector χ (A x)) :
    Nonempty (Block A χ) := by
  let F := charSpace L χ
  have hinv (x : E) (hx : x ∈ F) : B x ∈ F := by
    change InSector χ (L.symm (B x))
    have ha := hL (L.symm x)
    rw [L.apply_symm_apply] at ha
    rw [← ha, L.symm_apply_apply]
    exact hi _ hx
  have hs := hB.restrict_invariant hinv
  let b := hs.eigenvectorBasis rfl
  let pull := L.symm.toLinearMap.comp F.subtype
  have inj : Function.Injective pull := L.symm.injective.comp Subtype.val_injective
  refine ⟨⟨Module.finrank ℂ F, fun i => pull (b i), hs.eigenvalues rfl,
    ?_, ?_, ?_, fun i => (b i).property, ?_⟩⟩
  · intro i h
    exact b.orthonormal.linearIndependent.ne_zero i (inj (h.trans (map_zero pull).symm))
  · exact b.orthonormal.linearIndependent.map' pull (LinearMap.ker_eq_bot.mpr inj)
  · intro i
    have he := congrArg F.subtype (hs.apply_eigenvectorBasis rfl i)
    rw [map_smul] at he
    change A (L.symm (b i).val) = hs.eigenvalues rfl i • L.symm (b i).val
    rw [← Complex.coe_smul]
    apply L.injective
    rw [hL, map_smul, L.apply_symm_apply]
    exact he
  · intro x hx
    have hm : L x ∈ F := by
      change InSector χ (L.symm (L x))
      rwa [L.symm_apply_apply]
    let v : F := ⟨L x,hm⟩
    refine ⟨fun i => b.repr v i, ?_⟩
    have he := congrArg pull (b.sum_repr v)
    rw [map_sum] at he
    simp_rw [map_smul] at he
    exact (L.symm_apply_apply x).symm.trans he.symm
end Group

variable {n : ℕ} [NeZero n]
variable {A : Space (Mom n) →ₗ[ℂ] Space (Mom n)}

section Fourier
variable {T : Type} [Fintype T] [DecidableEq T] [AddCommGroup T]

omit [Fintype T] [DecidableEq T] in
theorem shift_mul (t u : T) (i : Idx T) :
    shift t (shift u i) = shift (t+u) i := by
  apply Subtype.ext
  change (i.val.map (Equiv.addLeft u).toEmbedding).map (Equiv.addLeft t).toEmbedding =
    i.val.map (Equiv.addLeft (t+u)).toEmbedding
  rw [map_map]
  congr 1
  ext a
  exact (add_assoc _ _ _).symm

omit [Fintype T] [DecidableEq T] in
theorem shift_id (i : Idx T) : shift 0 i = i := by
  apply (shift 0).injective
  rw [shift_mul, zero_add]

def fourierPart (ψ : AddChar T ℂ) (x : Space T) : Space T :=
  WithLp.toLp 1 fun i => ∑ t, ψ t * x (shift (-t) i)

omit [DecidableEq T] in
theorem part_sector (ψ : AddChar T ℂ) (x : Space T) : InSector ψ (fourierPart ψ x) := by
  intro t i
  change (∑ u, ψ u * x (shift (-u) (shift t i))) =
    ψ t * ∑ u, ψ u * x (shift (-u) i)
  rw [mul_sum]
  symm
  refine sum_equiv (Equiv.addLeft t) (by simp) fun j _ => ?_
  rw [show Equiv.addLeft t j = t+j from rfl, shift_mul, AddChar.map_add_eq_mul,
    mul_assoc, show -(t+j)+t = -j by abel]

theorem part_sum (e : T ≃ AddChar T ℂ) (x : Space T) :
    (∑ q, fourierPart (e q) x) = (Fintype.card T : ℂ) • x := by
  apply PiLp.ext
  intro i
  let pr := PiLp.projₗ 1 (𝕜 := ℂ) (fun _ : Idx T => ℂ) i
  change pr (∑ q, fourierPart (e q) x) = _
  rw [map_sum]
  change ∑ q, ∑ t, e q t * x (shift (-t) i) = (Fintype.card T : ℂ) * x i
  rw [sum_comm]
  have hh (t : T) : (∑ q, e q t) = ∑ ψ : AddChar T ℂ, ψ t := e.sum_comp (fun ψ => ψ t)
  simp_rw [← sum_mul, hh]
  simp [AddChar.sum_apply_eq_ite, shift_id]

omit [DecidableEq T] in
theorem parts_independent (e : T ≃ AddChar T ℂ) (v : T → Space T)
    (hv : ∀ q, InSector (e q) (v q)) (hz : ∑ q, v q = 0) : ∀ q, v q = 0 := by
  intro q
  apply PiLp.ext
  intro i
  apply Fintype.linearIndependent_iff.mp
    ((AddChar.linearIndependent T ℂ).comp e e.injective) (fun q => v q i) _ q
  funext t
  let pr := PiLp.projₗ 1 (𝕜 := ℂ) (fun _ : Idx T => ℂ) (shift t i)
  have he := congrArg pr hz
  rw [map_sum, map_zero] at he
  rw [Finset.sum_apply]
  change (∑ q, v q i * e q t) = (0 : ℂ)
  refine Eq.trans (sum_congr rfl fun j _ => ?_) he
  exact (mul_comm _ _).trans (hv j t i).symm

end Fourier

def Complete {S : Spectrum n} (D : Decomposition S A) : Prop :=
  (∀ c : S.Mode → ℂ, ∑ i ∈ S.modes, c i • D.vec i = 0 → ∀ i ∈ S.modes, c i = 0) ∧
  (∀ x, ∃ c : S.Mode → ℂ, x = ∑ i ∈ S.modes, c i • D.vec i)

theorem assemble (e : Mom n ≃ AddChar (Mom n) ℂ) (D : ∀ q, Block A (e q))
    (hp : ∀ x : Space (Mom n), x ≠ 0 → ∀ r : ℝ, A x = r • x → 0 ≤ r) :
    ∃ (S : Spectrum n) (V : Decomposition S A), Complete V := by
  classical
  let χ : Mom n → Mom n → ℂ := fun q => e q
  have hc : ∀ q, χ q 0 = 1 := fun q => (e q).map_zero_eq_one
  have hm : ∀ q a b, χ q (a+b) = χ q a * χ q b := fun q => (e q).map_add_eq_mul
  have hd : Function.Injective χ := DFunLike.coe_injective.comp e.injective
  choose c hw using fun q => (D q).expand _ (wave_inSector (hm q))
  have hn (q : Mom n) : (univ : Finset (Fin (D q).dim)).Nonempty := by
    by_contra hf
    have he := hw q
    rw [not_nonempty_iff_eq_empty.mp hf, sum_empty] at he
    exact wave_ne (hc q) he
  choose p _ hmax using fun q => exists_max_image univ (D q).val (hn q)
  let S : Spectrum n :=
    { Mode := Σ q, Fin (D q).dim
      modes := univ
      mom := fun i => i.1
      val := fun i => (D i.1).val i.2
      nonneg := fun i _ => hp _ ((D i.1).nonzero _) _ ((D i.1).eig i.2)
      pick := fun q => ⟨q,p q⟩
      pick_mem := fun _ => mem_univ _
      pick_mom := fun _ => rfl
      largest := fun i _ => hmax i.1 i.2 (mem_univ _) }
  refine ⟨S, ⟨χ,hc,fun i => (D i.1).vec i.2,fun i _ => (D i.1).nonzero i.2,?_,
    fun i _ => (D i.1).eig i.2,fun i _ => (D i.1).sector i.2,?_⟩, ?_, ?_⟩
  · rintro ⟨q,i⟩ _ ⟨r,j⟩ _ z he
    change (D q).vec i = z • (D r).vec j at he
    have hq : q = r := by
      apply hd
      apply char_unique ((D q).nonzero i) ((D q).sector i)
      rw [he]
      intro t k
      simp only [PiLp.smul_apply, smul_eq_mul, (D r).sector j t k]
      ring
    subst r
    have he' := (D q).independent.eq_of_smul_apply_eq_smul_apply 1 z i j one_ne_zero
      (by rwa [one_smul])
    subst j
    rfl
  · intro q
    refine ⟨fun i => c i.1 i.2, ?_⟩
    change wave (χ q) = ∑ i : Σ r, Fin (D r).dim with i.1 = q,
      c i.1 i.2 • (D i.1).vec i.2
    rw [sum_filter, Fintype.sum_sigma]
    simp only [← ite_sum_zero]
    simpa using hw q

  · intro f hf
    change (∑ i : Σ r, Fin (D r).dim, f i • (D i.1).vec i.2) = 0 at hf
    rw [Fintype.sum_sigma] at hf
    let v := fun r => ∑ j, f ⟨r,j⟩ • (D r).vec j
    have hv (r : Mom n) : InSector (e r) (v r) := by
      intro t i
      let pr := PiLp.projₗ 1 (𝕜 := ℂ) (fun _ : Idx (Mom n) => ℂ)
      change pr (shift t i) (v r) = e r t * pr i (v r)
      unfold v
      rw [map_sum, map_sum, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]
      exact congrArg (fun a => f ⟨r,k⟩ * a) ((D r).sector k t i)
    rintro ⟨r,k⟩ _
    exact Fintype.linearIndependent_iff.mp (D r).independent (fun j => f ⟨r,j⟩)
      (parts_independent e v hv hf r) k
  · intro x
    choose g hg using fun q => (D q).expand _ (part_sector (e q) x)
    let a := (Fintype.card (Mom n) : ℂ)
    have ha : a ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    refine ⟨fun i => a⁻¹ * g i.1 i.2, ?_⟩
    change x = ∑ i : Σ r, Fin (D r).dim, (a⁻¹ * g i.1 i.2) • (D i.1).vec i.2
    rw [Fintype.sum_sigma]
    simp_rw [mul_smul, ← Finset.smul_sum, ← hg]
    rw [part_sum, inv_smul_smul₀ ha]

/-- Neither eigendata nor characters are required as hypotheses. The
momentum indexing produced here is a bijection, not a choice of phases. -/
theorem complete_basis {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (L : Space (Mom n) ≃ₗ[ℂ] E)
    {B : E →ₗ[ℂ] E} (hB : B.IsSymmetric) (hL : ∀ x, L (A x) = B (L x))
    (hi : ∀ ψ : AddChar (Mom n) ℂ, ∀ x, InSector ψ x → InSector ψ (A x))
    (hp : ∀ x : Space (Mom n), x ≠ 0 → ∀ r : ℝ, A x = r • x → 0 ≤ r) :
    ∃ (S : Spectrum n) (V : Decomposition S A), Complete V := by
  let e : Mom n ≃ AddChar (Mom n) ℂ := Fintype.equivOfCardEq AddChar.card_eq.symm
  exact assemble e (fun q => Classical.choice (block_exists L hB hL (e q) (hi (e q)))) hp

def shifted (t : Mom n) (x : Space (Mom n)) : Space (Mom n) :=
  WithLp.toLp 1 fun i => x (shift t i)

/-- A positive Hilbert representative and translation covariance suffice
to obtain all the spectral data with correct multiplicity. -/
theorem simultaneous {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (L : Space (Mom n) ≃ₗ[ℂ] E)
    {B : E →ₗ[ℂ] E} (hB : B.IsPositive) (hL : ∀ x, L (A x) = B (L x))
    (hi : ∀ t x, shifted t (A x) = A (shifted t x)) :
    ∃ (S : Spectrum n) (V : Decomposition S A), Complete V := by
  apply complete_basis L hB.isSymmetric hL
  · intro ψ x hx t i
    have he : shifted t x = ψ t • x := PiLp.ext (hx t)
    have hr := hi t x
    rw [he, map_smul] at hr
    exact congrArg (fun y : Space (Mom n) => y i) hr
  · intro x hx r he
    have hn : L x ≠ 0 := by simpa using hx
    have h := hB.re_inner_nonneg_right (L x)
    rw [← hL, he, ← Complex.coe_smul, map_smul] at h
    change 0 ≤ RCLike.re (inner ℂ (L x) ((RCLike.ofReal r : ℂ) • L x)) at h
    rw [inner_smul_real_right,
      RCLike.smul_re, inner_self_eq_norm_sq] at h
    exact nonneg_of_mul_nonneg_left h (pow_pos (norm_pos_iff.mpr hn) _)

/-- Conditional only on finite operator identities, independent of a
choice of momenta, eigenvectors, expansion, or spectral estimates. -/
theorem simultaneous_band {κ h p : ℝ} (hn : 3 ≤ n)
    (hr : Regime p (bond κ) (activity κ h)) {w : Fn (Mom n)} {lam : ℝ}
    (hw : ∀ x, 0 < w x) (he : ∀ x, evolve (step (square n) κ h) w x = lam*w x)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L : Space (Mom n) ≃ₗ[ℂ] E) {B : E →ₗ[ℂ] E} (hB : B.IsPositive)
    (hL : ∀ x, L (IsingTransition n κ h w x) = B (L x))
    (hi : ∀ t x, shifted t (IsingTransition n κ h w x) = IsingTransition n κ h w (shifted t x)) :
    ∃ (S : Spectrum n) (V : Decomposition S (IsingTransition n κ h w)), Complete V ∧
      Separated S (lead p (bond κ) (activity κ h)) (err p (bond κ) (activity κ h)) := by
  obtain ⟨S, V, hv⟩ := simultaneous L hB hL hi
  exact ⟨S,V,hv,band_of_perron hn hr hw he V⟩

end Spin

#print axioms Spin.wave_inSector
#print axioms Spin.char_unique
#print axioms Spin.block_exists
#print axioms Spin.shift_mul
#print axioms Spin.shift_id
#print axioms Spin.part_sector
#print axioms Spin.part_sum
#print axioms Spin.parts_independent
#print axioms Spin.assemble
#print axioms Spin.complete_basis
#print axioms Spin.simultaneous
#print axioms Spin.simultaneous_band
