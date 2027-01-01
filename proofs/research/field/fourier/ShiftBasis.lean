import SpinTrace

/-!
A positive Ising transfer has a complete centered spectrum indexed by any
given enumeration of the translation characters. This specializes the
construction of Spin.assemble with the character labels retained. No
smallness or single-particle assumption is used.
-/
open Finset Spin IsingBand
noncomputable section
namespace WindingBand
variable {n : ℕ} [NeZero n] {κ h : ℝ}

/-- Supply an arbitrary identification with the Pontryagin dual.
The exact signs in the transfer trace refer to this identification. -/
abbrev Grid (n : ℕ) [NeZero n] := Mom n ≃ AddChar (Mom n) ℂ

def Mat (n : ℕ) [NeZero n] (κ h : ℝ) := step (Spin.square n) κ h

theorem stationary (hn : 3 ≤ n) (hκ : 0 < κ) (h : ℝ) :
    ∃ (v μ : Fn (Mom n)) (lam : ℝ),
      (∀ x, 0 < v x) ∧ 0 < lam ∧
      (∀ x, evolve (Mat n κ h) v x = lam*v x) ∧
      StationaryForm (Mat n κ h) v μ := by
  let P := Spin.square n
  have hact : 0 < activity κ h := Real.exp_pos _
  obtain ⟨B⟩ := comparable ∅ (matrix_pos P (bond_pos hκ).le hact)
  obtain ⟨q,hq,_,heq,_⟩ := perron B ∅
  let a := evolve (matrix P (bond κ) (activity κ h)) q ∅
  have ha : 0 < a := evolve_pos B hq ∅
  let v := fun x => diag κ x * q x
  have hv (x) : 0 < v x := mul_pos (Real.exp_pos _) (hq _)
  have he (x) : evolve (step P κ h) v x = (baseline (Mom n) κ h * a) * v x := by
    unfold v
    rw [physical_evolve _ (square_degree n hn), heq]
    unfold a
    ring
  have G := gas_form P (bond_pos hκ) hact hq ha heq
  have eq : kernel (step P κ h) v = kernel (matrix P (bond κ) (activity κ h)) q :=
    physical_kernel P (square_degree n hn) _ _ q
  refine ⟨_,_,_,hv,mul_pos (Real.exp_pos _) ha,he,G.pos,?_,?_,?_⟩
  · change ∀ x, ∑ y, kernel (step P κ h) v x y = 1
    rw [eq]
    exact G.prob
  · unfold Mat
    rw [eq]
    exact G.balance
  · intro f hf
    change 0 < ∑ x, _ * evolve (kernel (step P κ h) v) f x
    rw [eq]
    exact G.strict f hf

variable {A : Space (Mom n) →ₗ[ℂ] Space (Mom n)}

theorem labelled (e : Mom n ≃ AddChar (Mom n) ℂ) (D : ∀ q, Block A (e q))
    (hp : ∀ x : Space (Mom n), x ≠ 0 → ∀ r : ℝ, A x = r • x → 0 ≤ r) :
    ∃ (S : Spectrum n) (V : Decomposition S A), Complete V ∧ V.χ = fun q x => e q x := by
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
    fun i _ => (D i.1).eig i.2,fun i _ => (D i.1).sector i.2,?_⟩, ⟨?_,?_⟩,rfl⟩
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

theorem simultaneous_at (e : Grid n) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (L : Space (Mom n) ≃ₗ[ℂ] E)
    {B : E →ₗ[ℂ] E} (hB : B.IsPositive) (hL : ∀ x, L (A x) = B (L x))
    (hi : ∀ t x, shifted t (A x) = A (shifted t x)) :
    ∃ (S : Spectrum n) (V : Decomposition S A), Complete V ∧ V.χ = fun q x => e q x := by
  have hs (ψ : AddChar (Mom n) ℂ) (x : Space (Mom n)) (hx : InSector ψ x) : InSector ψ (A x) := by
    intro t i
    have he : shifted t x = ψ t • x := PiLp.ext (hx t)
    have hr := hi t x
    rw [he, map_smul] at hr
    exact congrArg (fun y : Space (Mom n) => y i) hr
  refine labelled e (fun q => Classical.choice (block_exists L hB.isSymmetric hL (e q) (hs (e q)))) ?_
  · intro x hx r he
    have hn : L x ≠ 0 := by simpa using hx
    have h := hB.re_inner_nonneg_right (L x)
    rw [← hL, he, ← Complex.coe_smul, map_smul] at h
    change 0 ≤ RCLike.re (inner ℂ (L x) ((RCLike.ofReal r : ℂ) • L x)) at h
    rw [inner_smul_real_right,
      RCLike.smul_re, inner_self_eq_norm_sq] at h
    exact nonneg_of_mul_nonneg_left h (pow_pos (norm_pos_iff.mpr hn) _)

theorem basis (e : Grid n) (hn : 3 ≤ n) (hκ : 0 < κ) (h : ℝ) :
    ∃ (v μ : Fn (Mom n)) (lam : ℝ) (S : Spectrum n)
       (D : Decomposition S (transition (Mat n κ h) v)),
      (∀ x, 0 < v x) ∧ 0 < lam ∧
      (∀ x, evolve (Mat n κ h) v x = lam*v x) ∧
      StationaryForm (Mat n κ h) v μ ∧ Complete D ∧ D.χ = fun q x => e q x := by
  obtain ⟨v,μ,lam,hv,hl,he,H⟩ := stationary hn hκ h
  obtain ⟨S,D,hc,he'⟩ := simultaneous_at e (liftedEq H) (hilbert_positive H)
    (intertwines H) (transition_commutes hv he)
  exact ⟨v,μ,lam,S,D,hv,hl,he,H,hc,he'⟩

end WindingBand
#print axioms WindingBand.stationary
#print axioms WindingBand.labelled
#print axioms WindingBand.simultaneous_at
#print axioms WindingBand.basis
