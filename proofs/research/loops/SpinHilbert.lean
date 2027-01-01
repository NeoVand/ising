import SpinMass
open Finset IsingBand
noncomputable section
namespace Spin

/-! # Complex Hilbert realization by real and imaginary representatives -/

variable {T : Type} [Fintype T] [DecidableEq T]
variable {W : Finset T → Finset T → ℝ} {w μ : Fn T}

abbrev Sample (T : Type) := EuclideanSpace ℂ (Finset T)

def weigh (μ : Fn T) : Fn T →ₗ[ℝ] Sample T where
  toFun f := WithLp.toLp 2 fun x => ((Real.sqrt (μ x) * f x : ℝ) : ℂ)
  map_add' f g := by
    apply PiLp.ext
    intro i
    change ((Real.sqrt _ * (f i + g i) : ℝ) : ℂ) = _
    simp [mul_add]
  map_smul' c f := by
    apply PiLp.ext
    intro i
    change ((Real.sqrt _ * (c * f i) : ℝ) : ℂ) = _
    simp [Complex.real_smul]
    ring

def joinC {E : Type} [AddCommGroup E] [Module ℂ E] (x y : E) := x + Complex.I • y

def pairC (f g : Fn T) : Space T := joinC (pack f) (pack g)
def imageC (μ f g : Fn T) := joinC (weigh μ f) (weigh μ g)
def zeroMean (μ f : Fn T) := ∑ x, μ x * f x = 0

omit [Fintype T] [DecidableEq T] in
theorem join_add {E : Type} [AddCommGroup E] [Module ℂ E] (L : Fn T →ₗ[ℝ] E)
    (f g h k : Fn T) :
    joinC (L (f+h)) (L (g+k)) = joinC (L f) (L g) + joinC (L h) (L k) := by
  simp only [joinC,map_add,smul_add]
  abel

omit [Fintype T] [DecidableEq T] in
theorem join_smul {E : Type} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] (L : Fn T →ₗ[ℝ] E) (a : ℂ) (f g : Fn T) :
    joinC (L (a.re • f - a.im • g)) (L (a.im • f + a.re • g)) =
      a • joinC (L f) (L g) := by
  conv_rhs => lhs; rw [← Complex.re_add_im a]
  simp only [joinC,map_add,map_sub,map_smul,add_smul,smul_add,smul_smul]
  rw [add_mul, mul_assoc (a.im : ℂ) Complex.I Complex.I, Complex.I_mul_I]
  module

theorem split_exists (H : StationaryForm W w μ) (x : Space T) :
    ∃ f g, zeroMean μ f ∧ zeroMean μ g ∧ pairC f g = x := by
  let R (a : Idx T → ℝ) := ∑ i, (a i / cost i.val) • hit i.val
  have hr (a : Idx T → ℝ) (k : Idx T) : pack (R a) k = (a k : ℂ) := by
    let pr := PiLp.projₗ 1 (𝕜 := ℂ) (fun _ : Idx T => ℂ) k
    change pr (pack (R a)) = _
    unfold R
    rw [map_sum, map_sum, sum_eq_single k]
    · rw [map_smul]
      change (a k / cost k.val) • (pack (hit k.val)) k = _
      rw [pack_hit, ite_eq_left rfl, Complex.real_smul, ← Complex.ofReal_mul,
        div_mul_cancel₀ _ (cost_pos _).ne']
    · intro j _ hj
      rw [map_smul]
      change (a j / cost j.val) • (pack (hit j.val)) k = _
      rw [pack_hit, ite_eq_right hj, smul_zero]
    · simp
  obtain ⟨f,⟨hf,hf0⟩,_⟩ := packed_centered H (R fun i => (x i).re)
  obtain ⟨g,⟨hg,hg0⟩,_⟩ := packed_centered H (R fun i => (x i).im)
  refine ⟨f,g,hf0,hg0,?_⟩
  apply PiLp.ext
  intro i
  simp only [pairC,joinC,hf,hg,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,hr]
  rw [mul_comm, Complex.re_add_im]

theorem split_unique (H : StationaryForm W w μ) {f g u v : Fn T}
    (hf : zeroMean μ f) (hg : zeroMean μ g) (hu : zeroMean μ u) (hv : zeroMean μ v)
    (he : pairC f g = pairC u v) : f = u ∧ g = v := by
  have eq (i : Idx T) := congrArg (fun z : Space T => z i) he
  have heq (i : Idx T) : pack f i = pack u i ∧ pack g i = pack v i := by
    have h := eq i
    change (pairC f g) i = (pairC u v) i at h
    simp only [pairC,joinC,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,pack_apply,
      mul_comm Complex.I] at h
    constructor
    · simpa [pack_apply] using congrArg Complex.re h
    · simpa [pack_apply] using congrArg Complex.im h
  exact ⟨(packed_centered H u).unique ⟨PiLp.ext fun i => (heq i).1,hf⟩ ⟨rfl,hu⟩,
    (packed_centered H v).unique ⟨PiLp.ext fun i => (heq i).2,hg⟩ ⟨rfl,hv⟩⟩

def lifted (H : StationaryForm W w μ) (x : Space T) :=
  let f := (split_exists H x).choose
  let g := (split_exists H x).choose_spec.choose
  imageC μ f g

theorem lift_pair (H : StationaryForm W w μ) {f g : Fn T}
    (hf : zeroMean μ f) (hg : zeroMean μ g) :
    lifted H (pairC f g) = imageC μ f g := by
  obtain ⟨ha,hb,hc⟩ := (split_exists H (pairC f g)).choose_spec.choose_spec
  obtain ⟨h1,h2⟩ := split_unique H ha hb hf hg hc
  exact congrArg₂ (imageC μ) h1 h2

omit [DecidableEq T] in
theorem zm_add {f g : Fn T} (hf : zeroMean μ f) (hg : zeroMean μ g) : zeroMean μ (f+g) := by
  unfold zeroMean at hf hg
  simp only [zeroMean,Pi.add_apply,mul_add,sum_add_distrib,hf,hg,add_zero]

omit [DecidableEq T] in
theorem zm_smul (r : ℝ) {f : Fn T} (hf : zeroMean μ f) : zeroMean μ (r • f) := by
  simp only [zeroMean, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm (μ _) r, ← mul_sum]
  rw [show ∑ x, μ x * f x = 0 from hf, mul_zero]

def toHilbert (H : StationaryForm W w μ) : Space T →ₗ[ℂ] Sample T where
  toFun := lifted H
  map_add' x y := by
    obtain ⟨f,g,hf,hg,rfl⟩ := split_exists H x
    obtain ⟨h,k,hh,hk,rfl⟩ := split_exists H y
    rw [lift_pair H hf hg,lift_pair H hh hk]
    unfold pairC
    rw [← join_add pack f g h k]
    exact (lift_pair H (zm_add hf hh) (zm_add hg hk)).trans (join_add (weigh μ) f g h k)
  map_smul' c x := by
    obtain ⟨f,g,hf,hg,rfl⟩ := split_exists H x
    rw [RingHom.id_apply,lift_pair H hf hg]
    unfold pairC
    rw [← join_smul pack c f g]
    have ha : zeroMean μ (c.re • f - c.im • g) := by
      rw [sub_eq_add_neg, ← neg_smul]
      exact zm_add (zm_smul _ hf) (zm_smul _ hg)
    exact (lift_pair H ha (zm_add (zm_smul _ hf) (zm_smul _ hg))).trans
      (join_smul (weigh μ) c f g)

theorem hilbert_pair (H : StationaryForm W w μ) {f g : Fn T}
    (hf : zeroMean μ f) (hg : zeroMean μ g) :
    toHilbert H (pairC f g) = imageC μ f g := lift_pair H hf hg

theorem hilbert_injective (H : StationaryForm W w μ) : Function.Injective (toHilbert H) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨f,g,hf,hg,rfl⟩ := split_exists H x
  rw [hilbert_pair H hf hg] at hx
  have hh (i) : (Real.sqrt (μ i) * f i : ℝ) + Complex.I * (Real.sqrt (μ i) * g i : ℝ) = 0 :=
    congrArg (fun z : Sample T => z i) hx
  have h1 : f = 0 := by
    funext i
    have hi : Real.sqrt (μ i) * f i = 0 := by simpa using congrArg Complex.re (hh i)
    exact (mul_eq_zero.mp hi).resolve_left (Real.sqrt_pos.mpr (H.pos _)).ne'
  have h2 : g = 0 := by
    funext i
    have hi : Real.sqrt (μ i) * g i = 0 := by simpa using congrArg Complex.im (hh i)
    exact (mul_eq_zero.mp hi).resolve_left (Real.sqrt_pos.mpr (H.pos _)).ne'
  simp [h1,h2,pairC,joinC]

omit [DecidableEq T] in
theorem weigh_inner (H : StationaryForm W w μ) (f g : Fn T) :
    inner ℂ (weigh μ f) (weigh μ g) = ((∑ x, μ x * f x * g x : ℝ) : ℂ) := by
  rw [PiLp.inner_apply,Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [RCLike.inner_apply]
  change ((Real.sqrt (μ x) * g x : ℝ) : ℂ) *
    (starRingEnd ℂ) ((Real.sqrt (μ x) * f x : ℝ) : ℂ) = _
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  linear_combination f x * g x * Real.sq_sqrt (H.pos x).le

theorem hilbert_form (H : StationaryForm W w μ) (x : Space T) :
    ∃ r : ℝ, 0 ≤ r ∧ inner ℂ (toHilbert H x) (toHilbert H (transition W w x)) = (r : ℂ) := by
  obtain ⟨f,g,hf,hg,rfl⟩ := split_exists H x
  let P := expect W w
  let Q := fun f : Fn T => ∑ i, μ i * f i * P f i
  have hq (j) : 0 ≤ Q j := by
    by_cases hj : j = 0
    · simp [hj,Q]
    exact (H.strict j hj).le
  have he : transition W w (pairC f g) = pairC (P f) (P g) := by
    unfold pairC joinC P
    rw [map_add,map_smul,expect_pack H.prob,expect_pack H.prob]
  refine ⟨Q f + Q g,add_nonneg (hq f) (hq g),?_⟩
  rw [he, hilbert_pair H hf hg, hilbert_pair H (packed_invariant H hf).2
    (packed_invariant H hg).2]
  unfold imageC joinC Q P
  simp only [inner_add_left, inner_add_right, inner_smul_right, inner_smul_left,
    Complex.conj_I, weigh_inner H, stationary_symm H g f, Complex.ofReal_add]
  ring_nf
  rw [Complex.I_sq]
  ring

def liftedEq (H : StationaryForm W w μ) := LinearEquiv.ofInjective _ (hilbert_injective H)

def hilbertOp (H : StationaryForm W w μ) :
    ↥(toHilbert H).range →ₗ[ℂ] ↥(toHilbert H).range := (liftedEq H).conj (transition W w)

theorem intertwines (H : StationaryForm W w μ) (x : Space T) :
    liftedEq H (transition W w x) = hilbertOp H (liftedEq H x) := by
  simp [hilbertOp, LinearEquiv.conj_apply]

theorem hilbert_positive (H : StationaryForm W w μ) :
    LinearMap.IsPositive (𝕜 := ℂ) (E := ↥(toHilbert H).range) (hilbertOp H) := by
  rw [LinearMap.isPositive_iff_complex]
  intro y
  obtain ⟨x,rfl⟩ := (liftedEq H).surjective y
  rw [← intertwines]
  change (RCLike.re (inner ℂ (toHilbert H (transition W w x)) (toHilbert H x)) : ℂ) =
    inner ℂ (toHilbert H (transition W w x)) (toHilbert H x) ∧
    0 ≤ RCLike.re (inner ℂ (toHilbert H (transition W w x)) (toHilbert H x))
  obtain ⟨r,hr,he⟩ := hilbert_form H x
  rw [← inner_conj_symm, he, Complex.conj_ofReal]
  exact ⟨rfl,hr⟩

variable {n : ℕ} [NeZero n] {κ h p : ℝ}

/-- Every positive physical eigenvector gives a complete list of
centered eigenmodes and the band estimate. -/
theorem band_complete (hn : 3 ≤ n) (hr : Regime p (bond κ) (activity κ h))
    {v : Fn (Mom n)} {lam : ℝ} (hv : ∀ x, 0 < v x)
    (he : ∀ x, evolve (step (square n) κ h) v x = lam*v x) :
    ∃ (S : Spectrum n) (V : Decomposition S (IsingTransition n κ h v)), Complete V ∧
      Separated S (lead p (bond κ) (activity κ h)) (err p (bond κ) (activity κ h)) := by
  obtain ⟨μ,H⟩ := ising_form hn hr hv he
  exact ising_band hn hr hv he (liftedEq H) (hilbert_positive H) (intertwines H)

/-- No spectral assumptions or input eigenvectors. -/
theorem physical_band (hn : 3 ≤ n) (hr : Regime p (bond κ) (activity κ h)) :
    ∃ (v : Fn (Mom n)) (lam : ℝ) (S : Spectrum n)
      (V : Decomposition S (IsingTransition n κ h v)),
      (∀ x, 0 < v x) ∧ 0 < lam ∧
      (∀ x, evolve (step (square n) κ h) v x = lam*v x) ∧ Complete V ∧
      Separated S (lead p (bond κ) (activity κ h)) (err p (bond κ) (activity κ h)) := by
  obtain ⟨v,lam,hv,ha,he,_⟩ := ising_operator n hn hr
  obtain ⟨S,V,hc,hb⟩ := band_complete hn hr hv he
  exact ⟨v,lam,S,V,hv,ha,he,hc,hb⟩

/-- Area-uniform weak-coupling statement. -/
theorem weak_band (hn : 3 ≤ n) (hκ : 0 < κ) (ht : κ < couplingCut) (hh : 0 ≤ h) :
    let z := activity κ h
    let p := base z
    let u := bond κ
    18 * err p u z < lead p u z ∧
    ∃ (v : Fn (Mom n)) (lam : ℝ) (S : Spectrum n)
      (V : Decomposition S (IsingTransition n κ h v)),
      (∀ x, 0 < v x) ∧ 0 < lam ∧
      (∀ x, evolve (step (square n) κ h) v x = lam*v x) ∧ Complete V ∧
      Separated S (lead p u z) (err p u z) :=
  ⟨(weak_region hκ ht hh).strict,physical_band hn (weak_region hκ ht hh)⟩

/-- Area-uniform strong-field statement. -/
theorem strong_band (hn : 3 ≤ n) (hκ : 0 < κ) (hh : fieldCut κ ≤ h) :
    let z := activity κ h
    let u := bond κ
    18 * err 0 u z < lead 0 u z ∧
    ∃ (v : Fn (Mom n)) (lam : ℝ) (S : Spectrum n)
      (V : Decomposition S (IsingTransition n κ h v)),
      (∀ x, 0 < v x) ∧ 0 < lam ∧
      (∀ x, evolve (step (square n) κ h) v x = lam*v x) ∧ Complete V ∧
      Separated S (lead 0 u z) (err 0 u z) :=
  ⟨(high_field_region hκ hh).strict,physical_band hn (high_field_region hκ hh)⟩

end Spin

#print axioms Spin.join_add
#print axioms Spin.join_smul
#print axioms Spin.split_exists
#print axioms Spin.split_unique
#print axioms Spin.lift_pair
#print axioms Spin.zm_add
#print axioms Spin.zm_smul
#print axioms Spin.hilbert_pair
#print axioms Spin.hilbert_injective
#print axioms Spin.weigh_inner
#print axioms Spin.hilbert_form
#print axioms Spin.intertwines
#print axioms Spin.hilbert_positive
#print axioms Spin.band_complete
#print axioms Spin.physical_band
#print axioms Spin.weak_band
#print axioms Spin.strong_band
